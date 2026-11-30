# ==============================================================================
# 05_make_tables.R
# Auto-generates LaTeX table bodies in paper/tables/ directly from output/*.csv
# so manuscript tables can never drift from replicated CSV outputs.
# ==============================================================================

library(data.table)

dir.create("paper/tables", recursive = TRUE, showWarnings = FALSE)

mod_dt <- fread("output/jkp_model_tests.csv")
ff6_an <- fread("output/kf_ff6_anchor.csv")
kf_rev <- fread("output/kf_unified_reversals.csv")
peso   <- fread("output/peso_rescue_crashes.csv")
ho     <- fread("output/jkp_holdout_37yr.csv")

tex_model_name <- c(
  "Time-Add. Stoch. Dis. (g=5)"     = "Time-add.\\ stoch.\\ disaster ($\\gamma=5$)",
  "Barro (g=6, b=35%)"              = "Barro (2006), $\\gamma=6$",
  "Barro (g=5, b=35%)"              = "Barro (2006), $\\gamma=5$",
  "Wachter (2013) Table I (g=3)"    = "Wachter (2013) Table I ($\\gamma=3$)",
  "Intermediary (p=5%, eta=3.5)"    = "Intermediary (binds 5\\%)",
  "Intermediary (p=10%, eta=3.0)"   = "Intermediary (binds 10\\%)",
  "Disapp. Aversion (16%, lam=3.5)" = "Disapp.\\ aversion (16\\%, $\\lambda=3.5$)",
  "Loss Aversion (50%, lam=3.00)"   = "Loss aversion (50\\%, $\\lambda=3.0$)",
  "Loss Aversion (50%, lam=2.25)"   = "Loss aversion (50\\%, $\\lambda=2.25$)",
  "Trunc. Linear (P0=5%)"           = "Truncated linear ($P_0 = 5\\%$)",
  "Campbell-Cochrane (1999) Habit"  = "Campbell-Cochrane (1999) habit",
  "Bansal-Yaron (2004) LRR"         = "Bansal-Yaron (2004) LRR"
)

# ------------------------------------------------------------------------------
# Table 1: JKP 14-Factor Model Tests (sorted by descending D / HJ+)
# ------------------------------------------------------------------------------
m1 <- copy(mod_dt)
setorder(m1, -ratio_vs_hjpos)
t1_lines <- c(
  "\\begin{tabular}{@{}lccccccc@{}}",
  "\\toprule",
  "Model & Mod $\\sigma/\\mu$ & Mod $L(m)$ & Dist.\\ Req & 95\\% BB CI & D / HJ+ & Gap (bp) & 12m Block CI \\\\",
  "\\midrule"
)
for (i in seq_len(nrow(m1))) {
  r <- m1[i]
  ent_str <- if (is.infinite(r$model_ent)) "$\\infty$" else sprintf("%.3f", r$model_ent)
  t1_lines <- c(t1_lines, sprintf(
    "%s & %.3f & %s & %.3f & $[%.2f, %.2f]$ & %.2fx & %.1f & $[%.1f, %.1f]$ \\\\",
    tex_model_name[r$model], r$model_vol, ent_str, r$q_req,
    r$q_lo, r$q_hi, r$ratio_vs_hjpos, r$gap_bp, r$gap_bb12_lo, r$gap_bb12_hi
  ))
}
t1_lines <- c(t1_lines, "\\bottomrule", "\\end{tabular}")
writeLines(t1_lines, "paper/tables/tab1_jkp_models.tex")

# ------------------------------------------------------------------------------
# Table 2: Kenneth French Incremental Reversals (Two-Point Anchor + Unified SDFs)
# ------------------------------------------------------------------------------
t2_lines <- c(
  "\\begin{tabular}{@{}llccccccc@{}}",
  "\\toprule",
  "Dataset & Model (Witness Portfolio) & Mod $\\sigma/\\mu$ & HJ+ & Dist.\\ Req & Mod $L(m)$ & BCZ & Gap (bp) & 12m Block CI \\\\",
  "\\midrule"
)
# Two-Point anchor rows (EW and Opt)
for (i in seq_len(nrow(ff6_an))) {
  r <- ff6_an[i]
  lbl <- if (grepl("Equal", r$panel)) "Two-Point $\\{0.61, 1.39\\}$ (EW)" else "Two-Point $\\{0.61, 1.39\\}$ (Opt)"
  t2_lines <- c(t2_lines, sprintf(
    "FF5+Mom ($N=6$) & %s & %.3f & %.3f & %.3f & %.4f & %.4f & %.2f & $[%.2f, %.2f]$ \\\\",
    lbl, r$mod_vol, r$hj_pos, r$dist_req, r$mod_ent, r$bcz, r$gap_bp, r$gap_ci12_lo, r$gap_ci12_hi
  ))
}
# Unified reversals (Loss Aversion on FF6, Time-Add Stoch Dis g=5 on Market)
rev_sub <- kf_rev[(dataset == "Monthly FF5+Mom (N=6)" & model == "Loss Aversion (50%, lam=2.25)") |
                  (dataset == "Monthly Market (N=1)"  & model == "Time-Add. Stoch. Dis. (g=5)")]
for (i in seq_len(nrow(rev_sub))) {
  r <- rev_sub[i]
  ds <- if (grepl("FF5", r$dataset)) "FF5+Mom ($N=6$)" else "Market ($N=1$)"
  t2_lines <- c(t2_lines, sprintf(
    "%s & %s & %.3f & %.3f & %.3f & %.4f & %.4f & %.2f & $[%.2f, %.2f]$ \\\\",
    ds, tex_model_name[r$model], r$mod_vol, r$hj_pos, r$dist_req, r$mod_ent, r$bcz,
    r$gap_bp, r$gap_ci12_lo, r$gap_ci12_hi
  ))
}
t2_lines <- c(t2_lines, "\\bottomrule", "\\end{tabular}")
writeLines(t2_lines, "paper/tables/tab2_kf_reversals.tex")

# ------------------------------------------------------------------------------
# Table 3: Missing-Crash Thresholds and 37-Year Out-of-Sample Holdout
# ------------------------------------------------------------------------------
t3_lines <- c(
  "\\begin{tabular}{@{}llcccccc@{}}",
  "\\toprule",
  "Dataset & Model & $p_{\\text{dis}}$ (mo.) & Top-$p$ Mass & Hist.\\ Vol.\\ & Worst Obs.\\ & Rescue Crash & Multiple of Vol. \\\\",
  "\\midrule"
)
# Order: JKP Full Barro g=5, JKP Holdout Barro g=5, JKP Full Barro g=6, JKP Full Wachter g=3, JKP Full Time-Add g=5, FF6 Barro g=5, FF6 Time-Add g=5
add_p_row <- function(ds_lbl, mod_lbl, p_pct, top_m, sd_pct, min_pct, rc_pct, rc_sd) {
  sprintf("%s & %s & %.3f\\%% & %.4f & %.2f\\%% & $%.1f\\%%$ & $%.1f\\%%$ & $%.1f\\times$ \\\\",
          ds_lbl, mod_lbl, p_pct, top_m, sd_pct, min_pct, rc_pct, rc_sd)
}

p_b5 <- peso[dataset == "JKP 14 Factors" & model == "Barro (g=5, b=35%)"]
ho_b5 <- ho[grepl("Barro", model)]
t3_lines <- c(t3_lines,
  add_p_row("JKP Full (1951--2025)", "Barro (2006), $\\gamma=5, b=35\\%$",
            p_b5$p_dis_pct, (p_b5$p_dis_pct / 100) * p_b5$m_dis_mean, p_b5$port_sd_pct, p_b5$port_min_pct, p_b5$rescue_crash_pct, p_b5$rescue_crash_sd),
  add_p_row("JKP Holdout (1988--2025)", "Barro (2006), $\\gamma=5, b=35\\%$",
            p_b5$p_dis_pct, (p_b5$p_dis_pct / 100) * p_b5$m_dis_mean, ho_b5$oos_sd_pct, ho_b5$oos_min_pct, ho_b5$oos_rescue_pct, ho_b5$oos_rescue_sd)
)
for (nm in c("Barro (g=6, b=35%)", "Wachter (2013) Table I (g=3)", "Time-Add. Stoch. Dis. (g=5)")) {
  r <- peso[dataset == "JKP 14 Factors" & model == nm]
  if (nrow(r) == 1) {
    t3_lines <- c(t3_lines, add_p_row("JKP Full (1951--2025)", tex_model_name[nm],
      r$p_dis_pct, (r$p_dis_pct / 100) * r$m_dis_mean, r$port_sd_pct, r$port_min_pct, r$rescue_crash_pct, r$rescue_crash_sd))
  }
}
for (nm in c("Barro (g=5, b=35%)", "Time-Add. Stoch. Dis. (g=5)")) {
  r <- peso[dataset == "Monthly FF5+Mom" & model == nm]
  if (nrow(r) == 1) {
    t3_lines <- c(t3_lines, add_p_row("FF5+Mom (1963--2026)", tex_model_name[nm],
      r$p_dis_pct, (r$p_dis_pct / 100) * r$m_dis_mean, r$port_sd_pct, r$port_min_pct, r$rescue_crash_pct, r$rescue_crash_sd))
  }
}
t3_lines <- c(t3_lines, "\\bottomrule", "\\end{tabular}")
writeLines(t3_lines, "paper/tables/tab3_peso_holdout.tex")

cat("Auto-generated paper/tables/tab1_jkp_models.tex, tab2_kf_reversals.tex, and tab3_peso_holdout.tex.\n")
