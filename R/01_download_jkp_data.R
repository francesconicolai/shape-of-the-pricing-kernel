# ==============================================================================
# 01_download_jkp_data.R
# Replicable download of:
#   (1) Jensen, Kelly, and Pedersen (2023) US 13 factor themes + Market (monthly, vw_cap)
#   (2) Kenneth French FF5 + Momentum + RF (monthly & annual)
# All from public URLs with zero local-only dependencies.
# ==============================================================================

library(data.table)
library(curl)

dir.create("data/jkp", recursive = TRUE, showWarnings = FALSE)
dir.create("data/kf",  recursive = TRUE, showWarnings = FALSE)

# 1. Download JKP US 13 themes and US market (monthly, vw_cap)
jkp_base <- "https://jkpfactors-data.s3.amazonaws.com/public"
jkp_files <- list(
  themes = list(
    url  = paste0(jkp_base, "/%5Busa%5D_%5Ball_themes%5D_%5Bmonthly%5D_%5Bvw_cap%5D.zip"),
    dest = "data/jkp/usa_all_themes_monthly_vw_cap.zip"
  ),
  mkt = list(
    url  = paste0(jkp_base, "/%5Busa%5D_%5Bmkt%5D_%5Bmonthly%5D_%5Bvw_cap%5D.zip"),
    dest = "data/jkp/usa_mkt_monthly_vw_cap.zip"
  )
)

for (nm in names(jkp_files)) {
  if (!file.exists(jkp_files[[nm]]$dest)) {
    cat("Downloading JKP", nm, "...\n")
    curl_download(jkp_files[[nm]]$url, jkp_files[[nm]]$dest)
  }
  unzip(jkp_files[[nm]]$dest, exdir = "data/jkp")
}

# 2. Download Kenneth French FF3 (long RF back to 1926), FF5, and Momentum
kf_base <- "https://mba.tuck.dartmouth.edu/pages/faculty/ken.french/ftp"
kf_zips <- c(
  ff3 = "F-F_Research_Data_Factors_CSV.zip",
  ff5 = "F-F_Research_Data_5_Factors_2x3_CSV.zip",
  mom = "F-F_Momentum_Factor_CSV.zip"
)
for (nm in names(kf_zips)) {
  dest <- file.path("data/kf", kf_zips[[nm]])
  if (!file.exists(dest)) {
    cat("Downloading KF", nm, "...\n")
    curl_download(paste0(kf_base, "/", kf_zips[[nm]]), dest)
  }
  unzip(dest, exdir = "data/kf")
}

parse_kf <- function(path, freq = c("monthly", "annual")) {
  freq <- match.arg(freq)
  lines <- readLines(path, warn = FALSE)
  pat <- if (freq == "monthly") "^\\s*[0-9]{6}\\s*," else "^\\s*[0-9]{4}\\s*,"
  idx <- which(grepl(pat, lines))
  br <- which(diff(idx) > 1)
  b_end <- if (length(br) > 0) idx[br[1]] else tail(idx, 1)
  dt <- fread(text = paste(c(lines[idx[1] - 1], lines[idx[1]:b_end]), collapse = "\n"),
              na.strings = c("-99.99", "-999"))
  setnames(dt, 1, "date")
  dt[, date := as.integer(trimws(as.character(date)))]
  for (col in setdiff(names(dt), "date")) dt[, (col) := as.numeric(get(col)) / 100]
  dt
}

ff3_csv <- list.files("data/kf", pattern = "F-F_Research_Data_Factors\\.CSV$", full.names = TRUE, ignore.case = TRUE)[1]
ff5_csv <- list.files("data/kf", pattern = "F-F_Research_Data_5_Factors_2x3\\.CSV$", full.names = TRUE, ignore.case = TRUE)[1]
mom_csv <- list.files("data/kf", pattern = "F-F_Momentum_Factor\\.CSV$", full.names = TRUE, ignore.case = TRUE)[1]

rf_long <- parse_kf(ff3_csv, "monthly")[, .(ym = date, RF)]

# 3. Build JKP US 13 Themes + Market monthly panel
themes_csv <- list.files("data/jkp", pattern = "all_themes.*\\.csv$", full.names = TRUE, ignore.case = TRUE)[1]
mkt_csv    <- list.files("data/jkp", pattern = "mkt.*\\.csv$", full.names = TRUE, ignore.case = TRUE)[1]

dt_th  <- fread(themes_csv)
dt_mkt <- fread(mkt_csv)
to_ym <- function(d) as.integer(substr(gsub("-", "", as.character(d)), 1, 6))
dt_th[, ym := to_ym(date)]
dt_mkt[, ym := to_ym(date)]

th_wide   <- dcast(dt_th, ym ~ name, value.var = "ret")
mkt_clean <- dt_mkt[, .(ym, Market = ret)]

jkp_monthly <- merge(mkt_clean, th_wide, by = "ym")
jkp_monthly <- merge(jkp_monthly, rf_long, by = "ym")
jkp_monthly <- na.omit(jkp_monthly)
# Pin exact paper sample window (Nov 1951 - Dec 2025, T = 890)
jkp_monthly <- jkp_monthly[ym >= 195111L & ym <= 202512L]
setorder(jkp_monthly, ym)
theme_cols <- sort(setdiff(names(th_wide), "ym"))
setcolorder(jkp_monthly, c("ym", "RF", "Market", theme_cols))
saveRDS(jkp_monthly, "data/jkp/jkp_us_themes_monthly.rds")

# 4. Build Kenneth French FF5 + Momentum monthly & annual panels (pinned sample windows)
for (freq in c("monthly", "annual")) {
  ff5 <- parse_kf(ff5_csv, freq)
  mom <- parse_kf(mom_csv, freq)
  setnames(mom, 2, "MOM")
  kf_dt <- na.omit(merge(ff5, mom, by = "date"))
  if (freq == "monthly") {
    kf_dt <- kf_dt[date >= 196307L & date <= 202609L]
  } else {
    kf_dt <- kf_dt[date >= 1964L & date <= 2025L]
  }
  setorder(kf_dt, date)
  saveRDS(kf_dt, file.path("data/kf", paste0("kf_ff6_", freq, ".rds")))
  cat(sprintf("Saved data/kf/kf_ff6_%s.rds: T = %d (%d to %d)\n",
              freq, nrow(kf_dt), min(kf_dt$date), max(kf_dt$date)))
}

cat(sprintf("Saved data/jkp/jkp_us_themes_monthly.rds: T = %d (%d to %d), N = %d factors\n",
            nrow(jkp_monthly), min(jkp_monthly$ym), max(jkp_monthly$ym), length(theme_cols) + 1L))
