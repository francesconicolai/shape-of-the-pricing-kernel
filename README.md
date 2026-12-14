# Replication Package: The Shape of the Pricing Kernel

**Author:** Francesco Nicolai (BI Norwegian Business School)

This repository contains all R and Rcpp code needed to download the public return datasets and reproduce every empirical table and figure in *The Shape of the Pricing Kernel*. No proprietary data or WRDS credentials are required.

## Quick Start

1. Install R (>= 4.3) with a C++ compiler (Rtools on Windows, Xcode Command Line Tools on macOS, or `build-essential` on Linux) and the required CRAN packages:

```r
install.packages(c("data.table", "Rcpp", "lpSolve", "nloptr", "curl", "ggplot2", "patchwork", "scales", "ragg"))
```

2. From the root of this directory, run the full pipeline in one command:

```bash
Rscript run_all.R
```

Total runtime is approximately 6 to 8 minutes on a standard desktop (dominated by the 2,000,000-draw rare-disaster simulations and the `B = 300` exact linear-programming Bayesian bootstrap for the upper superquantile bound). Pre-computed CSV outputs and figures are already included in `output/` and `figures/` for immediate inspection.

## Public Data Sources

`R/01_download_jkp_data.R` downloads both external datasets automatically into `data/`:

1. **Jensen, Kelly, and Pedersen (2023) Global Factor Data** (`https://jkpfactors.com/data`, public S3 bucket `https://jkpfactors-data.s3.amazonaws.com/public/`): US 13 factor themes and US market excess return, monthly capped value-weighted (`vw_cap`), November 1951 to December 2025 (`T = 890`, `N = 14`).
2. **Kenneth French Data Library** (`https://mba.tuck.dartmouth.edu/pages/faculty/ken.french/data_library.html`): Fama-French 5 Factors, Momentum Factor, and Treasury-bill rate `RF`, July 1963 to September 2026 (`T = 759`, `N = 6`).

Live data providers occasionally revise historical observations slightly; small last-decimal differences can arise if the upstream files are updated after November 2026.

## Script-to-Output Mapping

| Script | Purpose | Outputs | Paper Exhibits |
| :--- | :--- | :--- | :--- |
| `R/01_download_jkp_data.R` | Download and parse public JKP and Kenneth French panels | `data/jkp/*.rds`, `data/kf/*.rds` | Section 5.1 |
| `R/02_run_jkp_analysis.R` | Nonnegative HJ, BCZ entropy, distributional bounds, pricing errors, parametric frontiers, FF6 two-point anchor, full-sample rescue crashes | `output/jkp_model_tests.csv`, `output/jkp_skew_frontier.csv`, `output/jkp_rejecting_weights.csv`, `output/kf_ff6_anchor.csv`, `output/kf_unified_reversals.csv`, `output/peso_rescue_crashes.csv` | Tables 1, 2, 3 (full sample); Figures 1, 2, 3B |
| `R/04_holdout_and_bb300.R` | 37-year JKP out-of-sample holdout (1951:11-1988:11 train, 1988:12-2025:12 test) and `B = 300` exact LP Bayesian bootstrap for upper superquantile | `output/jkp_holdout_37yr.csv`, `output/jkp_lorenz_bounds.csv` | Table 3 (holdout); Figure 3A |
| `R/03_make_figures.R` | Publication-quality `ggplot2` figures using `R/paperfig.R` | `figures/fig1_jkp_model_tests.{pdf,png}`, `figures/fig2_jkp_admissible_frontier.{pdf,png}`, `figures/fig3_jkp_tail_and_weights.{pdf,png}` | Figures 1, 2, 3 |

## Computing Environment

All reported results and runtime benchmarks were generated on:

- **OS:** Microsoft Windows 11 Enterprise (64-bit)
- **CPU:** 13th Gen Intel Core i9-13900H (14 cores / 20 threads)
- **RAM:** 96 GB
- **Software:** R 4.5.3 (2026-03-11 ucrt, 64-bit)

### CRAN Package Versions (`sessionInfo()`)

- `data.table` 1.18.2.1
- `Rcpp` 1.1.1
- `lpSolve` 5.6.23
- `nloptr` 2.2.1
- `curl` 7.0.0
- `ggplot2` 4.0.2
- `patchwork` 1.3.2
- `scales` 1.4.0
- `ragg` 1.5.2

## Lean 4 Formal Verification

The `lean/` folder contains a standalone Lean 4 (`v4.32.2`) + Mathlib formalization of the paper's theoretical results (48 verified theorems across five files, zero `sorry`, zero warnings, standard axioms only, checked automatically by GitHub Actions), including Theorem 1 in both coupling and operational sorted quantile form, the full finite-state Strassen convex-order equivalence for complete markets, Gaussian MGF and correlation formulas, BCZ entropy, the rescue crash formula, and admissible-shape properties. See [lean/README.md](lean/README.md) for a plain-language overview and build instructions.

## License

Code is released under the MIT License (see `LICENSE`).
