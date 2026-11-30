# ==============================================================================
# run_all.R
# Single-command replication pipeline for "The Shape of the Pricing Kernel".
# Usage from package root: Rscript run_all.R
# ==============================================================================

req_pkgs <- c("data.table", "Rcpp", "lpSolve", "nloptr", "curl", "ggplot2", "patchwork", "scales")
missing_pkgs <- req_pkgs[!vapply(req_pkgs, requireNamespace, logical(1), quietly = TRUE)]
if (length(missing_pkgs) > 0) {
  stop(
    "Missing required CRAN packages: ", paste(missing_pkgs, collapse = ", "), "\n",
    "Install them first with:\n  install.packages(c(",
    paste(sprintf('"%s"', missing_pkgs), collapse = ", "), "))"
  )
}

cat("=== Step 1/4: Downloading public JKP US 13 themes + Market & Kenneth French FF6 ===\n")
source("R/01_download_jkp_data.R")

cat("\n=== Step 2/4: Running JKP & KF model tests, frontiers, and rescue crashes ===\n")
source("R/02_run_jkp_analysis.R")

cat("\n=== Step 3/4: Running 37-year JKP holdout & B=300 exact LP superquantile BB ===\n")
source("R/04_holdout_and_bb300.R")

cat("\n=== Step 4/5: Generating publication-quality ggplot2 figures ===\n")
source("R/03_make_figures.R")

cat("\n=== Step 5/5: Auto-generating LaTeX table bodies from CSVs ===\n")
source("R/05_make_tables.R")

cat("\n=== Replication complete. Outputs in output/, figures/, and paper/tables/ ===\n")
