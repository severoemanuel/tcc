# Análise quantitativa de fatores fundamentalistas e retornos de ações brasileiras.
# As etapas acompanham a metodologia do TCC; as diferenças de cobertura e de
# construção das variáveis em relação ao texto são registradas nos logs.

options(stringsAsFactors = FALSE, scipen = 999, timeout = 120)

# 1. Configuração do projeto e validação das dependências
script_arg <- grep("^--file=", commandArgs(trailingOnly = FALSE), value = TRUE)
project_dir <- if (length(script_arg)) {
  dirname(normalizePath(
    sub("^--file=", "", script_arg[[1]]),
    winslash = "/",
    mustWork = TRUE
  ))
} else {
  normalizePath(getwd(), winslash = "/", mustWork = TRUE)
}

data_path <- file.path(project_dir, "stock_cvm_data_rows.csv")
output_dir <- file.path(project_dir, "resultados")
dir.create(output_dir, showWarnings = FALSE, recursive = TRUE)

if (!file.exists(data_path)) {
  stop("Arquivo obrigatório não encontrado: ", data_path)
}

args <- commandArgs(trailingOnly = TRUE)
fundamentals_only <- "--fundamentals-only" %in% args
models_only <- "--models-only" %in% args
if (fundamentals_only && models_only) {
  stop("Use apenas uma das opções: --fundamentals-only ou --models-only.")
}
required_packages <- if (fundamentals_only) {
  character()
} else if (models_only) {
  c("plm", "lmtest")
} else {
  c("quantmod", "plm", "lmtest", "jsonlite")
}
missing_packages <- required_packages[
  !vapply(required_packages, requireNamespace, logical(1), quietly = TRUE)
]
if (length(missing_packages)) {
  stop(
    "Instale os pacotes R necessários antes de executar: ",
    paste(missing_packages, collapse = ", ")
  )
}

# 2. Leitura e higienização da base contábil (TCC, 4.1-4.2)
read_input <- function(path, required_columns) {
  data <- utils::read.csv(
    path,
    stringsAsFactors = FALSE,
    na.strings = c("", "NA", "NULL", "null"),
    check.names = FALSE,
    colClasses = "character",
    fileEncoding = "UTF-8"
  )
  absent <- setdiff(required_columns, names(data))
  if (length(absent)) {
    stop("Colunas ausentes em ", basename(path), ": ", paste(absent, collapse = ", "))
  }
  data
}

as_number <- function(x) suppressWarnings(as.numeric(x))
nonempty <- function(x) !is.na(x) & nzchar(trimws(x))

quality_variables <- c(
  "returnOnEquity", "returnOnAssets", "roic", "profitMargins",
  "grossMargins", "operatingMargins", "revenueGrowth"
)
value_variables <- c(
  "priceToBook", "priceToSales", "pAssets", "enterpriseToRevenue"
)
factor_variables <- c(quality_variables, value_variables)

winsorize <- function(x) {
  valid <- is.finite(x)
  if (sum(valid) < 2L) return(x)
  limits <- stats::quantile(
    x[valid],
    probs = c(0.01, 0.99),
    names = FALSE,
    na.rm = TRUE
  )
  x[valid] <- pmin(pmax(x[valid], limits[[1]]), limits[[2]])
  x
}

winsorize_by_quarter <- function(data, variable) {
  result <- data[[variable]]
  quarter_rows <- split(seq_len(nrow(data)), as.character(data$quarter_end))
  for (indices in quarter_rows) result[indices] <- winsorize(result[indices])
  result
}

outcome_days <- c(
  t_mais_1 = 90,
  t_mais_2 = 180,
  t_mais_3 = 270,
  t_mais_4 = 360,
  acumulado_12m = 365
)

maximum_stock_return_by_horizon <- c(
  t_mais_1 = 3,
  t_mais_2 = 5,
  t_mais_3 = 5,
  t_mais_4 = 5,
  acumulado_12m = 5
)

apply_return_sanity_filter <- function(data) {
  if (
    "return_sanity_filter_applied" %in% names(data) &&
      all(data$return_sanity_filter_applied %in% TRUE)
  ) {
    return(list(data = data, diagnostics = NULL))
  }

  diagnostics <- lapply(names(outcome_days), function(horizon) {
    stock_return_variable <- paste0("stock_total_return_", horizon)
    excess_return_variable <- paste0("excess_return_", horizon)
    return_end_variable <- paste0("return_end_", horizon)
    required <- c(stock_return_variable, excess_return_variable)
    absent <- setdiff(required, names(data))
    if (length(absent)) {
      stop(
        "Colunas ausentes para o filtro de sanidade: ",
        paste(absent, collapse = ", ")
      )
    }

    stock_return <- data[[stock_return_variable]]
    excess_return <- data[[excess_return_variable]]
    rejected <- !is.na(stock_return) & (
      !is.finite(stock_return) |
        stock_return < -1 |
        stock_return > maximum_stock_return_by_horizon[[horizon]]
    )
    invalid_excess <- !is.na(excess_return) & !is.finite(excess_return)
    rejected[is.na(rejected)] <- FALSE
    invalid_excess[is.na(invalid_excess)] <- FALSE

    list(
      stock_return_variable = stock_return_variable,
      excess_return_variable = excess_return_variable,
      return_end_variable = return_end_variable,
      rejected = rejected,
      invalid_excess = invalid_excess,
      diagnostics = data.frame(
      horizonte = horizon,
      retorno_minimo = -1,
      retorno_maximo = maximum_stock_return_by_horizon[[horizon]],
      observacoes_com_retorno = sum(!is.na(stock_return)),
      cotacoes_excluidas = sum(rejected),
      retornos_excedentes_invalidos = sum(invalid_excess)
      )
    )
  })

  filter_results <- diagnostics
  for (result in filter_results) {
    data[[result$stock_return_variable]][result$rejected] <- NA_real_
    data[[result$excess_return_variable]][
      result$rejected | result$invalid_excess
    ] <- NA_real_
    if (result$return_end_variable %in% names(data)) {
      data[[result$return_end_variable]][result$rejected] <- as.Date(NA)
    }
  }
  data$return_sanity_filter_applied <- TRUE
  list(
    data = data,
    diagnostics = do.call(
      rbind,
      lapply(filter_results, function(result) result$diagnostics)
    )
  )
}

pooled_descriptive_statistics <- function(data, variables) {
  rows <- lapply(variables, function(variable) {
    values <- data[[variable]]
    values <- values[is.finite(values)]
    quantiles <- if (length(values)) {
      stats::quantile(
        values,
        probs = c(0.25, 0.5, 0.75),
        names = FALSE
      )
    } else {
      rep(NA_real_, 3L)
    }
    data.frame(
      variavel = variable,
      observacoes = length(values),
      media = if (length(values)) mean(values) else NA_real_,
      mediana = quantiles[[2]],
      desvio_padrao = if (length(values) > 1L) stats::sd(values) else NA_real_,
      minimo = if (length(values)) min(values) else NA_real_,
      primeiro_quartil = quantiles[[1]],
      terceiro_quartil = quantiles[[3]],
      maximo = if (length(values)) max(values) else NA_real_
    )
  })
  do.call(rbind, rows)
}

fundamentals <- read_input(
  data_path,
  c("ticker", "companyName", "periodEnd", factor_variables)
)
fundamentals$quarter_end <- as.Date(substr(fundamentals$periodEnd, 1, 10))
if (anyNA(fundamentals$quarter_end)) {
  stop("A coluna periodEnd contém datas inválidas.")
}
fundamentals <- fundamentals[
  nonempty(fundamentals$ticker) &
    # fundamentals$quarter_end >= as.Date("2011-01-01") &
    # fundamentals$quarter_end <= as.Date("2026-09-30"),
    fundamentals$quarter_end >= as.Date("2011-01-01") &
    fundamentals$quarter_end <= as.Date("2025-12-31"),
  ,
  drop = FALSE
]
if (!nrow(fundamentals)) {
  stop("Nenhum registro foi encontrado entre 2011Q1 e 2025Q4.")
}
message(
  "[TCC | 4.1] Base contábil carregada: ", nrow(fundamentals),
  " observações de ", length(unique(fundamentals$ticker)),
  " ativos entre 2011Q1 e 2025Q4."
)

duplicate_rows <- duplicated(fundamentals[c("ticker", "quarter_end")])
if (any(duplicate_rows)) {
  examples <- unique(fundamentals[duplicate_rows, c("ticker", "periodEnd")])
  stop(
    "Há mais de um registro por ticker e trimestre na base CVM. Exemplos: ",
    paste(utils::capture.output(print(utils::head(examples, 5))), collapse = " ")
  )
}

financial_tickers <- c(
  "ABCB4", "B3SA3", "BAZA3", "BBAS3", "BBDC3", "BBDC4", "BBSE3", "BEES3",
  "BEES4", "BGIP3", "BGIP4", "BMEB3", "BMEB4", "BMGB4", "BMIN3", "BMIN4",
  "BNBR3", "BPAC11", "BPAC3", "BPAC5", "BPAN4", "BPAR3", "BRBI11", "BRIV3",
  "BRIV4", "BRSR3", "BRSR5", "BRSR6", "BSLI3", "BSLI4", "CXSE3", "IRBR3",
  "ITSA4", "ITUB3", "ITUB4", "MERC3", "MERC4", "PINE3", "PINE4", "PSSA3",
  "RPAD3", "RPAD5", "RPAD6", "SANB11", "SANB3", "SANB4", "WIZC3"
)
# A base CVM deste projeto não possui setor econômico; o filtro é uma
# aproximação reproduzível por lista de tickers e palavras no nome empresarial.
company_names_ascii <- iconv(fundamentals$companyName, to = "ASCII//TRANSLIT")
company_names_ascii[is.na(company_names_ascii)] <- fundamentals$companyName[
  is.na(company_names_ascii)
]
financial_name_pattern <- paste(
  "\\b(BANCO|BANC|SEGUR|RESSEGUR|FINANCEIR|CORRETOR|CREDITO|",
  "PREVID|BOLSA DE VALORES|LEASING)",
  sep = ""
)
financial_by_name <- grepl(
  financial_name_pattern,
  toupper(company_names_ascii),
  perl = TRUE
)
financial_by_name[is.na(financial_by_name)] <- FALSE
financial_by_ticker <- fundamentals$ticker %in% financial_tickers
excluded <- financial_by_name | financial_by_ticker
excluded_companies <- fundamentals[
  excluded,
  c("ticker", "companyName", "periodEnd"),
  drop = FALSE
]
if (!nrow(excluded_companies)) {
  excluded_companies$exclusion_basis <- ifelse(
    financial_by_ticker[excluded],
    "ticker listado como instituição financeira",
    "nome empresarial indica atividade financeira"
  )
  utils::write.csv(
    unique(excluded_companies),
    file.path(output_dir, "exclusoes_setoriais.csv"),
    row.names = FALSE,
    na = "",
    fileEncoding = "UTF-8"
  )
  fundamentals <- fundamentals[!excluded, , drop = FALSE]
}
message(
  "[TCC | 4.2] Filtro financeiro por ticker e nome empresarial: ",
  sum(excluded), " observações excluídas; ",
  length(unique(fundamentals$ticker)), " ativos permanecem."
)
if (!nrow(fundamentals)) {
  stop("O filtro setorial removeu todas as observações da amostra.")
}

for (variable in factor_variables) {
  fundamentals[[variable]] <- as_number(fundamentals[[variable]])
  fundamentals[[variable]][!is.finite(fundamentals[[variable]])] <- NA_real_
}
for (variable in value_variables) {
  fundamentals[[variable]][
    !is.finite(fundamentals[[variable]]) | fundamentals[[variable]] <= 0
  ] <- NA_real_
}

# 3. Padronização cross-sectional e geração dos fatores QUALITY e VALUE (TCC, 4.3)
fit_quarter_pca <- function(rows, variables, factor_name, quarter) {
  values <- as.matrix(rows[variables])
  storage.mode(values) <- "double"
  for (j in seq_len(ncol(values))) values[, j] <- winsorize(values[, j])

  deviations <- apply(values, 2, stats::sd, na.rm = TRUE)
  usable <- is.finite(deviations) & deviations > 0
  values <- values[, usable, drop = FALSE]
  if (ncol(values) < 2L) return(rep(NA_real_, nrow(rows)))

  centers <- colMeans(values, na.rm = TRUE)
  deviations <- apply(values, 2, stats::sd, na.rm = TRUE)
  standardized <- sweep(values, 2, centers, "-")
  standardized <- sweep(standardized, 2, deviations, "/")
  complete <- stats::complete.cases(standardized)
  minimum_n <- max(10L, ncol(standardized) + 1L)
  if (sum(complete) < minimum_n) return(rep(NA_real_, nrow(rows)))

  pca <- stats::prcomp(
    standardized[complete, , drop = FALSE],
    center = FALSE,
    scale. = FALSE
  )
  score <- rep(NA_real_, nrow(rows))
  pc1 <- pca$x[, 1]
  direction <- suppressWarnings(stats::cor(
    pc1,
    rowMeans(standardized[complete, , drop = FALSE])
  ))
  if (!is.finite(direction) || direction == 0) {
    direction <- sum(pca$rotation[, 1])
  }
  if (direction < 0) {
    pc1 <- -pc1
    pca$rotation[, 1] <- -pca$rotation[, 1]
  }
  score[complete] <- pc1

  explained <- pca$sdev^2 / sum(pca$sdev^2)
  pca_loadings[[length(pca_loadings) + 1L]] <<- data.frame(
    quarter_end = quarter,
    factor = factor_name,
    variable = rownames(pca$rotation),
    pc1_loading = pca$rotation[, 1],
    pc1_variance_explained = explained[[1]],
    n_firms = sum(complete)
  )
  score
}

fundamentals$quality <- NA_real_
fundamentals$value <- NA_real_
pca_loadings <- list()
quarter_rows <- split(
  seq_len(nrow(fundamentals)),
  as.character(fundamentals$quarter_end)
)
for (quarter in names(quarter_rows)) {
  indices <- quarter_rows[[quarter]]
  rows <- fundamentals[indices, , drop = FALSE]
  fundamentals$quality[indices] <- fit_quarter_pca(
    rows, quality_variables, "QUALITY", as.Date(quarter)
  )
  fundamentals$value[indices] <- fit_quarter_pca(
    rows, value_variables, "VALUE", as.Date(quarter)
  )
}
winsorized_pca_inputs <- fundamentals[c("quarter_end", factor_variables)]
for (variable in factor_variables) {
  winsorized_pca_inputs[[variable]] <- winsorize_by_quarter(
    winsorized_pca_inputs,
    variable
  )
}
pca_input_statistics <- pooled_descriptive_statistics(
  winsorized_pca_inputs,
  factor_variables
)
pca_input_statistics$fator <- ifelse(
  pca_input_statistics$variavel %in% quality_variables,
  "QUALITY",
  "VALUE"
)
pca_input_statistics <- pca_input_statistics[c(
  "fator",
  "variavel",
  setdiff(names(pca_input_statistics), c("fator", "variavel"))
)]
utils::write.csv(
  pca_input_statistics,
  file.path(
    output_dir,
    "analise_descritiva_variaveis_pca_pos_winsorizacao.csv"
  ),
  row.names = FALSE,
  na = "",
  fileEncoding = "UTF-8"
)
fundamentals$available_on <- fundamentals$quarter_end + 45
message(
  "[TCC | 4.3-4.4] Escores trimestrais calculados; sinais contábeis ",
  "defasados em 45 dias para reduzir viés de antecipação."
)
message(
  "[TCC | 4.3] Estatísticas das ", length(factor_variables),
  " variáveis de entrada das PCAs salvas após winsorização trimestral P1-P99."
)

utils::write.csv(
  fundamentals,
  file.path(output_dir, "fundamentos_pca.csv"),
  row.names = FALSE,
  na = "",
  fileEncoding = "UTF-8"
)
if (length(pca_loadings)) {
  utils::write.csv(
    do.call(rbind, pca_loadings),
    file.path(output_dir, "pca_cargas.csv"),
    row.names = FALSE,
    na = "",
    fileEncoding = "UTF-8"
  )
}
missingness <- data.frame(
  variable = c(factor_variables, "quality", "value"),
  missing_n = vapply(
    fundamentals[c(factor_variables, "quality", "value")],
    function(x) sum(is.na(x)),
    integer(1)
  ),
  missing_percent = vapply(
    fundamentals[c(factor_variables, "quality", "value")],
    function(x) mean(is.na(x)) * 100,
    numeric(1)
  )
)
utils::write.csv(
  missingness,
  file.path(output_dir, "diagnosticos_fundamentos.csv"),
  row.names = FALSE,
  na = "",
  fileEncoding = "UTF-8"
)

message(
  "A amostra usa 2011Q1–2025Q4. A base CVM não contém setor econômico nem ",
  "data individual de divulgação; o filtro financeiro é uma aproximação por ",
  "ticker e nome empresarial, e a defasagem de 45 dias não comprova a data ",
  "efetiva de publicação de cada demonstração."
)
message(
  "[TCC | 4.1] Período da amostra: 2011Q1–2025Q4 (60 trimestres), "
)
message(
  "PCAs concluídos: ", nrow(fundamentals), " observações após o filtro; ",
  sum(!is.na(fundamentals$quality)), " escores QUALITY e ",
  sum(!is.na(fundamentals$value)), " escores VALUE válidos."
)
if (!models_only) {
  utils::write.csv(
    pooled_descriptive_statistics(fundamentals, c("quality", "value")),
    file.path(output_dir, "analise_descritiva_pos_winsorizacao.csv"),
    row.names = FALSE,
    na = "",
    fileEncoding = "UTF-8"
  )
}

if (!fundamentals_only) {
  if (models_only) {
    panel_path <- file.path(output_dir, "painel_modelagem_completo.csv")
    if (!file.exists(panel_path)) {
      stop("Painel existente não encontrado para reestimar os modelos: ", panel_path)
    }
    panel_data <- utils::read.csv(
      panel_path,
      stringsAsFactors = FALSE,
      na.strings = c("", "NA", "NULL", "null"),
      check.names = FALSE,
      fileEncoding = "UTF-8"
    )
    required_panel_columns <- c(
      "ticker", "quarter_end", "quality", "value", "momentum_medium",
      unlist(lapply(
        c("t_mais_1", "t_mais_2", "t_mais_3", "t_mais_4", "acumulado_12m"),
        function(horizon) c(
          paste0("stock_total_return_", horizon),
          paste0("excess_return_", horizon),
          paste0("market_premium_", horizon)
        )
      ))
    )
    absent_panel_columns <- setdiff(required_panel_columns, names(panel_data))
    if (length(absent_panel_columns)) {
      stop(
        "Colunas ausentes no painel existente: ",
        paste(absent_panel_columns, collapse = ", ")
      )
    }
    panel_data$quarter_end <- as.Date(panel_data$quarter_end)
    if (anyNA(panel_data$quarter_end)) {
      stop("O painel existente contém datas de trimestre inválidas.")
    }
    message("[TCC | 5] Reestimando modelos com o painel existente.")
  } else {
  date_one_year_before <- function(date) {
    as.Date(format(date, "%Y-%m-%d")) - 365
  }
  quote_on_or_after <- function(series, date, price_column = "close") {
    candidates <- which(
      series$date >= date &
        is.finite(series[[price_column]]) &
        series[[price_column]] > 0
    )
    if (!length(candidates)) return(NULL)
    series[candidates[[1]], , drop = FALSE]
  }
  quote_on_or_before <- function(series, date, price_column = "close") {
    candidates <- which(
      series$date <= date &
        is.finite(series[[price_column]]) &
        series[[price_column]] > 0
    )
    if (!length(candidates)) return(NULL)
    series[candidates[[length(candidates)]], , drop = FALSE]
  }

  min_signal_date <- min(fundamentals$available_on)
  max_signal_date <- max(fundamentals$available_on)
  price_from_date <- date_one_year_before(min_signal_date) - 10
  price_to_date <- max_signal_date + 365 + 10
  tickers <- sort(unique(fundamentals$ticker))
  prices <- list()
  price_status <- data.frame(
    ticker = character(),
    status = character(),
    details = character()
  )

  message(
    "[TCC | 4.1] Consultando preços históricos no Yahoo Finance para ",
    length(tickers), " ativos; sem cache local."
  )

  download_ticker_prices <- function(ticker, from_date, to_date) {
    yahoo_ticker <- if (grepl("\\.SA$", ticker)) ticker else paste0(ticker, ".SA")
    result <- NULL
    last_error <- NULL

    for (attempt in seq_len(3L)) {
      result <- tryCatch(
        quantmod::getSymbols(
          yahoo_ticker,
          src = "yahoo",
          from = from_date,
          to = to_date + 1,
          auto.assign = FALSE,
          warnings = FALSE
        ),
        error = function(error) {
          last_error <<- conditionMessage(error)
          NULL
        }
      )
      if (!is.null(result)) break
      if (attempt < 3L) Sys.sleep(attempt)
    }

    if (is.null(result)) {
      return(list(
        data = NULL,
        status = "erro",
        details = last_error
      ))
    }

    close <- as.numeric(quantmod::Cl(result)[, 1])
    adjusted <- tryCatch(
      as.numeric(quantmod::Ad(result)[, 1]),
      error = function(error) rep(NA_real_, length(close))
    )
    dates <- as.Date(zoo::index(result))
    has_adjusted <- length(close) > 0L &&
      length(dates) == length(close) &&
      length(adjusted) == length(close) &&
      all(is.finite(adjusted) & adjusted > 0)

    if (!has_adjusted) adjusted <- close

    list(
      data = data.frame(date = dates, close = close, adjusted = adjusted),
      status = if (has_adjusted) "preco_ajustado" else "fallback_fechamento",
      details = if (has_adjusted) {
        "Yahoo Finance: Adjusted Close"
      } else {
        "Preço ajustado indisponível; usado Close sem ajuste de proventos."
      }
    )
  }

  for (i in seq_along(tickers)) {
    ticker <- tickers[[i]]
    download <- download_ticker_prices(ticker, price_from_date, price_to_date)
    if (!is.null(download$data)) {
      prices[[ticker]] <- download$data
    }

    price_status <- rbind(
      price_status,
      data.frame(
        ticker = ticker,
        status = download$status,
        details = download$details
      )
    )

    if (i %% 25L == 0L || i == length(tickers)) {
      message(
        "Preços Yahoo Finance: ", i, "/", length(tickers),
        " ativos consultados; ", sum(price_status$status == "erro"),
        " falha(s) até o momento."
      )
    }
  }
  utils::write.csv(
    price_status,
    file.path(output_dir, "status_download_precos.csv"),
    row.names = FALSE,
    na = "",
    fileEncoding = "UTF-8"
  )
  if (!length(prices)) {
    stop(
      "Nenhum preço de ativo foi obtido no Yahoo Finance. Consulte ",
      file.path(output_dir, "status_download_precos.csv")
    )
  }
  failed_prices <- sum(price_status$status == "erro")
  if (failed_prices > 0L) {
    warning(
      failed_prices,
      " ativo(s) sem cotação no Yahoo Finance; confira ",
      file.path(output_dir, "status_download_precos.csv")
    )
  }
  if (any(price_status$status == "fallback_fechamento")) {
    warning(
      sum(price_status$status == "fallback_fechamento"),
      " ativo(s) usaram Close sem ajuste de proventos; confira status_download_precos.csv."
    )
  }

  message(
    "[TCC | 4.4] Preços individuais obtidos para ", length(prices),
    " de ", length(tickers), " ativos."
  )

  market_result <- tryCatch(
    quantmod::getSymbols(
      "^BVSP",
      src = "yahoo",
      from = price_from_date,
      to = price_to_date + 1,
      auto.assign = FALSE,
      warnings = FALSE
    ),
    error = function(e) {
      stop("Falha ao obter o Ibovespa no Yahoo Finance: ", conditionMessage(e))
    }
  )
  market_prices <- data.frame(
    date = as.Date(zoo::index(market_result)),
    close = as.numeric(quantmod::Cl(market_result)[, 1])
  )
  message("[TCC | 4.4] Série histórica do Ibovespa obtida.")

  # 4. Taxas livres de risco e retornos futuros (TCC, 4.4)
  fetch_cdi <- function(start_date, end_date) {
    years <- seq(
      as.integer(format(start_date, "%Y")),
      as.integer(format(end_date, "%Y"))
    )
    responses <- lapply(years, function(year) {
      first <- max(start_date, as.Date(sprintf("%d-01-01", year)))
      last <- min(end_date, as.Date(sprintf("%d-12-31", year)))
      url <- paste0(
        "https://api.bcb.gov.br/dados/serie/bcdata.sgs.12/dados?formato=json",
        "&dataInicial=",
        utils::URLencode(format(first, "%d/%m/%Y"), reserved = TRUE),
        "&dataFinal=",
        utils::URLencode(format(last, "%d/%m/%Y"), reserved = TRUE)
      )
      last_error <- NULL
      response <- NULL
      for (attempt in seq_len(3L)) {
        response <- tryCatch({
          text <- paste(
            readLines(url, warn = FALSE, encoding = "UTF-8"),
            collapse = ""
          )
          jsonlite::fromJSON(text)
        }, error = function(e) {
          last_error <<- conditionMessage(e)
          NULL
        })
        if (!is.null(response)) break
        if (attempt < 3L) Sys.sleep(attempt)
      }
      if (is.null(response)) {
        stop(
          "Falha ao consultar o CDI do BCB para ",
          format(first), " a ", format(last), ": ", last_error
        )
      }
      response
    })
    data <- do.call(rbind, responses)
    if (is.null(data) || !nrow(data)) {
      stop("A série CDI do BCB retornou dados vazios.")
    }
    data.frame(
      date = as.Date(data$data, format = "%d/%m/%Y"),
      daily_rate = as_number(gsub(",", ".", data$valor, fixed = TRUE)) / 100
    )
  }

  cdi_end_date <- min(price_to_date, Sys.Date())
  message("[TCC | 4.4] Consultando série diária do CDI no Banco Central.")
  cdi <- fetch_cdi(price_from_date, cdi_end_date)

  compound_cdi <- function(start_date, end_date) {
    if (end_date > max(cdi$date, na.rm = TRUE)) return(NA_real_)
    rates <- cdi$daily_rate[cdi$date > start_date & cdi$date <= end_date]
    if (!length(rates) || any(!is.finite(rates))) return(NA_real_)
    prod(1 + rates) - 1
  }
  market_return <- function(start_date, end_date) {
    start_quote <- quote_on_or_after(market_prices, start_date)
    end_quote <- quote_on_or_after(market_prices, end_date)
    if (is.null(start_quote) || is.null(end_quote)) return(NA_real_)
    end_quote$close / start_quote$close - 1
  }

  panel_data <- fundamentals[c(
    "ticker", "quarter_end", "available_on", "quality", "value"
  )]
  panel_data$momentum_start <- as.Date(rep(NA_character_, nrow(panel_data)))
  panel_data$momentum_end <- as.Date(rep(NA_character_, nrow(panel_data)))
  panel_data$momentum_medium_raw <- NA_real_

  for (horizon in names(outcome_days)) {
    panel_data[[paste0("return_end_", horizon)]] <-
      as.Date(rep(NA_character_, nrow(panel_data)))
    panel_data[[paste0("stock_total_return_", horizon)]] <- NA_real_
    panel_data[[paste0("excess_return_", horizon)]] <- NA_real_
    panel_data[[paste0("market_premium_", horizon)]] <- NA_real_
  }

  for (i in seq_len(nrow(fundamentals))) {
    row <- fundamentals[i, ]
    series <- prices[[row$ticker]]
    if (is.null(series)) next

    signal_date <- row$available_on
    momentum_start <- quote_on_or_after(
      series,
      date_one_year_before(signal_date),
      "adjusted"
    )
    momentum_end <- quote_on_or_before(series, signal_date, "adjusted")
    if (
      !is.null(momentum_start) && !is.null(momentum_end) &&
        momentum_start$date < momentum_end$date &&
        as.numeric(momentum_end$date - momentum_start$date) >= 350
    ) {
      panel_data$momentum_start[i] <- momentum_start$date
      panel_data$momentum_end[i] <- momentum_end$date
      panel_data$momentum_medium_raw[i] <-
        momentum_end$adjusted / momentum_start$adjusted - 1
    }

    entry_quote <- quote_on_or_after(series, signal_date, "adjusted")
    if (
      is.null(entry_quote) ||
        !is.finite(entry_quote$adjusted) ||
        entry_quote$adjusted <= 0
    ) next
    for (horizon in names(outcome_days)) {
      end_quote <- quote_on_or_after(
        series,
        entry_quote$date + outcome_days[[horizon]],
        "adjusted"
      )
      if (
        is.null(end_quote) ||
          !is.finite(end_quote$adjusted) ||
          end_quote$adjusted <= 0
      ) next
      stock_return <- end_quote$adjusted / entry_quote$adjusted - 1
      risk_free_return <- compound_cdi(entry_quote$date, end_quote$date)
      market_future_return <- market_return(entry_quote$date, end_quote$date)

      panel_data[[paste0("return_end_", horizon)]][i] <- end_quote$date
      panel_data[[paste0("stock_total_return_", horizon)]][i] <- stock_return
      panel_data[[paste0("excess_return_", horizon)]][i] <-
        stock_return - risk_free_return
      panel_data[[paste0("market_premium_", horizon)]][i] <-
        market_future_return - risk_free_return
    }
  }

  message(
    "[TCC | 4.4] Retornos futuros da ação e prêmios de mercado calculados ",
    "para horizontes de 90, 180, 270, 360 e 365 dias."
  )

  panel_data$momentum_medium <- winsorize_by_quarter(
    panel_data,
    "momentum_medium_raw"
  )
  message(
    "[TCC | 4.4] Controle de momentum calculado com janela retrospectiva de ",
    "12 meses e winsorizado por trimestre"
  )
  }

  returns_already_winsorized <- (
    "excess_returns_winsorized" %in% names(panel_data) &&
      all(panel_data$excess_returns_winsorized %in% TRUE)
  )
  sanity_filter <- apply_return_sanity_filter(panel_data)
  panel_data <- sanity_filter$data
  if (!is.null(sanity_filter$diagnostics)) {
    utils::write.csv(
      sanity_filter$diagnostics,
      file.path(output_dir, "diagnosticos_filtro_sanidade_retornos.csv"),
      row.names = FALSE,
      na = "",
      fileEncoding = "UTF-8"
    )
    rejected_quotes <- sum(sanity_filter$diagnostics$cotacoes_excluidas)
    if (rejected_quotes > 0L) returns_already_winsorized <- FALSE
    message(
      "[TCC | 4.4] Filtro de sanidade: ", rejected_quotes,
      " retorno(s) removido(s). Limites: -100% a +300% em 90 dias e ",
      "-100% a +500% nos horizontes de 180 a 365 dias."
    )
  } else {
    message("[TCC | 4.4] Filtro de sanidade já aplicado ao painel.")
  }

  excess_return_variables <- grep(
    "^excess_return_",
    names(panel_data),
    value = TRUE
  )
  if (!returns_already_winsorized) {
    for (variable in excess_return_variables) {
      panel_data[[variable]] <- winsorize_by_quarter(panel_data, variable)
    }
  }
  panel_data$excess_returns_winsorized <- TRUE
  descriptive_variables <- c(
    "quality",
    "value",
    "momentum_medium",
    grep(
      "^(stock_total_return|excess_return|market_premium)_",
      names(panel_data),
      value = TRUE
    )
  )
  utils::write.csv(
    pooled_descriptive_statistics(panel_data, descriptive_variables),
    file.path(
      output_dir,
      if (models_only) {
        "analise_descritiva_pos_winsorizacao_modelo_reestimado.csv"
      } else {
        "analise_descritiva_pos_winsorizacao.csv"
      }
    ),
    row.names = FALSE,
    na = "",
    fileEncoding = "UTF-8"
  )
  utils::write.csv(
    panel_data,
    file.path(output_dir, "painel_modelagem_completo.csv"),
    row.names = FALSE,
    na = "",
    fileEncoding = "UTF-8"
  )
  message(
    if (returns_already_winsorized) {
      "[TCC | 4.4] Painel já marcado como winsorizado; mantendo os retornos."
    } else {
      paste0(
        "[TCC | 4.4] Retornos excedentes winsorizados por trimestre nos ",
        "percentis 1% e 99% antes da estimação."
      )
    }
  )

  # 5. Estimação, seleção de painel e diagnósticos (TCC, 4.5-4.7)
  estimate_panel_model <- function(data, horizon, label) {
    dependent <- paste0("excess_return_", horizon)
    market_control <- paste0("market_premium_", horizon)
    required_variables <- c(
      dependent, "quality", "value", market_control, "momentum_medium"
    )
    model_data <- data[
      stats::complete.cases(data[required_variables]),
      ,
      drop = FALSE
    ]
    if (!nrow(model_data)) {
      stop("Nenhuma observação completa para estimar o modelo ", label, ".")
    }
    if (anyDuplicated(model_data[c("ticker", "quarter_end")])) {
      stop("Há observações repetidas por ticker e trimestre no modelo ", label, ".")
    }
    message(
      "[TCC | 4.5] Estimando ", label, " com ",
      nrow(model_data), " observações completas."
    )

    output_suffix <- paste0("_", horizon)
    utils::write.csv(
      model_data,
      file.path(output_dir, paste0("painel_modelagem", output_suffix, ".csv")),
      row.names = FALSE,
      na = "",
      fileEncoding = "UTF-8"
    )
    panel <- plm::pdata.frame(
      model_data,
      index = c("ticker", "quarter_end")
    )
    model_formula <- stats::as.formula(paste(
      dependent, "~ quality + value +", market_control, "+ momentum_medium"
    ))
    pooled <- plm::plm(model_formula, data = panel, model = "pooling")
    fixed <- plm::plm(
      model_formula,
      data = panel,
      model = "within",
      effect = "individual"
    )
    random <- plm::plm(
      model_formula,
      data = panel,
      model = "random",
      effect = "individual"
    )

    diagnostics <- list()
    record_test <- function(test_name, expression) {
      result <- tryCatch(expression, error = function(e) e)
      if (inherits(result, "error")) {
        diagnostics[[length(diagnostics) + 1L]] <<- data.frame(
          test = test_name,
          statistic = NA_real_,
          p_value = NA_real_,
          status = "erro",
          details = conditionMessage(result)
        )
      } else {
        diagnostics[[length(diagnostics) + 1L]] <<- data.frame(
          test = test_name,
          statistic = unname(result$statistic[[1]]),
          p_value = result$p.value,
          status = "ok",
          details = ""
        )
      }
    }
    record_test(
      "F de Chow (pooled vs. efeitos fixos)",
      plm::pFtest(fixed, pooled)
    )
    record_test(
      "LM de Breusch-Pagan (efeitos aleatórios)",
      plm::plmtest(pooled, effect = "individual", type = "bp")
    )
    record_test(
      "Hausman (efeitos fixos vs. aleatórios)",
      plm::phtest(fixed, random)
    )
    record_test("Wooldridge (autocorrelação)", plm::pwartest(fixed))
    record_test(
      "Pesaran CD (dependência transversal)",
      plm::pcdtest(fixed, test = "cd")
    )

    residuals_by_firm <- split(
      as.numeric(stats::residuals(fixed)),
      as.character(panel$ticker)
    )
    residuals_by_firm <- residuals_by_firm[lengths(residuals_by_firm) > 1L]
    if (length(residuals_by_firm) > 1L) {
      degrees <- lengths(residuals_by_firm)
      variances <- vapply(residuals_by_firm, function(x) mean(x^2), numeric(1))
      pooled_variance <- sum(degrees * variances) / sum(degrees)
      wald_statistic <- sum(degrees * (variances / pooled_variance - 1)^2 / 2)
      diagnostics[[length(diagnostics) + 1L]] <- data.frame(
        test = "Wald modificado (heterocedasticidade por firma)",
        statistic = wald_statistic,
        p_value = stats::pchisq(
          wald_statistic,
          df = length(degrees),
          lower.tail = FALSE
        ),
        status = "ok",
        details = ""
      )
    }

    diagnostics_data <- do.call(rbind, diagnostics)
    utils::write.csv(
      diagnostics_data,
      file.path(output_dir, paste0("diagnosticos", output_suffix, ".csv")),
      row.names = FALSE,
      na = "",
      fileEncoding = "UTF-8"
    )
    p_value <- function(test_name) {
      match <- diagnostics_data$p_value[diagnostics_data$test == test_name]
      if (length(match)) match[[1]] else NA_real_
    }
    chow_p <- p_value("F de Chow (pooled vs. efeitos fixos)")
    lm_p <- p_value("LM de Breusch-Pagan (efeitos aleatórios)")
    hausman_p <- p_value("Hausman (efeitos fixos vs. aleatórios)")
    selected_model <- if (
      (is.finite(chow_p) && chow_p < 0.05) ||
        (is.finite(hausman_p) && hausman_p < 0.05) ||
        !is.finite(chow_p) || !is.finite(hausman_p)
    ) {
      fixed
    } else if (is.finite(lm_p) && lm_p < 0.05) {
      random
    } else {
      pooled
    }

    message(
      "[TCC | 4.5-4.7] Especificação selecionada para ", label, ": ",
      selected_model$args$model, "; testes diagnósticos registrados."
    )

    # O TCC especifica efeitos fixos; aqui pooled, fixos e aleatórios são
    # comparados por testes para selecionar a especificação empiricamente.
    # A matriz vcovDC aplica erros-padrão robustos com dupla clusterização.
    robust_vcov <- plm::vcovDC(selected_model, type = "HC1")
    robust_results <- lmtest::coeftest(selected_model, vcov. = robust_vcov)
    
    r_squared <- summary(selected_model)$r.squared
    diagnostics_for_display <- diagnostics_data
    diagnostics_for_display$p_value <- formatC(
      diagnostics_for_display$p_value,
      format = "g",
      digits = 6
    )

    model_summary <- capture.output({
      cat("Modelo: ", label, "\n", sep = "")
      cat(
        "Especificação selecionada: ",
        selected_model$args$model,
        "\n",
        sep = ""
      )
      cat(
        "R-quadrado (Within R²):", round(r_squared[[1]], 5),
        " | R² Ajustado:", round(r_squared[[2]], 5), "\n"
      )
      cat(
        "Retorno da ação: Yahoo Finance Adjusted Close, quando disponível.\n",
        "Janela de informação: dados contábeis com lag de 45 dias.\n",
        sep = ""
      )
      cat("Observações do painel: ", nrow(model_data), "\n\n", sep = "")
      print(robust_results)
      cat("\n\nTestes diagnósticos:\n")
      print(diagnostics_for_display, row.names = FALSE)
    })
    writeLines(
      model_summary,
      file.path(output_dir, paste0("resultado_modelo", output_suffix, ".txt")),
      useBytes = TRUE
    )
    data.frame(
      modelo = label,
      variavel_dependente = dependent,
      observacoes = nrow(model_data),
      especificacao_selecionada = selected_model$args$model
    )
  }

  model_labels <- c(
    t_mais_1 = "Retorno excedente acumulado em t+1 (90 dias)",
    t_mais_2 = "Retorno excedente acumulado em t+2 (180 dias)",
    t_mais_3 = "Retorno excedente acumulado em t+3 (270 dias)",
    t_mais_4 = "Retorno excedente acumulado em t+4 (360 dias)",
    acumulado_12m = "Retorno excedente acumulado em 12 meses (365 dias)"
  )
  model_summaries <- lapply(names(outcome_days), function(horizon) {
    estimate_panel_model(panel_data, horizon, model_labels[[horizon]])
  })
  utils::write.csv(
    do.call(rbind, model_summaries),
    file.path(output_dir, "resumo_modelos.csv"),
    row.names = FALSE,
    na = "",
    fileEncoding = "UTF-8"
  )
  message(
    "Análise concluída. Resultados salvos em: ",
    normalizePath(output_dir, winslash = "/", mustWork = TRUE)
  )
} else {
  message("Modo --fundamentals-only: etapa de preços e modelos não executada.")
}
