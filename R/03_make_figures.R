# ==============================================================================
# 03_make_figures.R
# Generates three publication-quality ggplot2 figures from the revised JKP
# outputs using R/paperfig.R (Okabe-Ito palette, Arial 9pt, direct labels,
# vector PDF + 300 dpi PNG).
# ==============================================================================

library(data.table)
library(ggplot2)
library(patchwork)
source("R/paperfig.R")

theme_set(theme_paper("full", grid = TRUE))

mod_dt <- fread("output/jkp_model_tests.csv")
lor_dt <- fread("output/jkp_lorenz_bounds.csv")
fr_dt  <- fread("output/jkp_skew_frontier.csv")
wt_dt  <- fread("output/jkp_rejecting_weights.csv")

hj_val     <- mod_dt$hj_req[1]
hj_pos_val <- mod_dt$hj_pos_req[1]

# ------------------------------------------------------------------------------
# Figure 1: Model Volatility vs Distributional Bound on JKP (N=14)
# ------------------------------------------------------------------------------
m1 <- copy(mod_dt)
name_map <- c(
  "Time-Add. Stoch. Dis. (g=5)"     = "Time-add. stoch. disaster (g = 5)",
  "Barro (g=6, b=35%)"              = "Barro (2006), gamma = 6",
  "Barro (g=5, b=35%)"              = "Barro (2006), gamma = 5",
  "Intermediary (p=5%, eta=3.5)"    = "Intermediary constraint (5%)",
  "Wachter (2013) Table I (g=3)"    = "Wachter (2013) Table I, gamma = 3",
  "Intermediary (p=10%, eta=3.0)"   = "Intermediary constraint (10%)",
  "Disapp. Aversion (16%, lam=3.5)" = "Disappointment aversion (16%)",
  "Loss Aversion (50%, lam=3.00)"   = "Loss aversion (50%, lam = 3.0)",
  "Loss Aversion (50%, lam=2.25)"   = "Loss aversion (50%, lam = 2.25)",
  "Campbell-Cochrane (1999) Habit"  = "Campbell-Cochrane (1999) habit",
  "Trunc. Linear (P0=5%)"           = "Truncated linear (P0 = 5%)",
  "Bansal-Yaron (2004) LRR"         = "Bansal-Yaron (2004) LRR"
)
m1[, label := factor(name_map[model], levels = rev(unname(name_map)))]
m1[, ratio_lbl := sprintf("%.1fx HJ+", ratio_vs_hjpos)]

m1_pts <- rbindlist(list(
  m1[, .(label, x = model_vol, series = "Model volatility")],
  m1[, .(label, x = q_req,     series = "Distributional bound (95% BB CI)")]
))
m1_pts[, series := factor(series, levels = c("Model volatility", "Distributional bound (95% BB CI)"))]

p_fig1 <- ggplot(m1, aes(y = label)) +
  ref_line(x = hj_pos_val) +
  annotate("text", x = hj_pos_val * 0.93, y = 12.45,
           label = sprintf("Nonneg. HJ (%.2f)", hj_pos_val),
           hjust = 1, vjust = 0.5, colour = paper_ref_colour, size = fs(8)) +
  geom_segment(aes(x = model_vol, xend = q_req, yend = label),
               colour = "#CCCCCC", linewidth = lw(1.0)) +
  geom_errorbar(aes(xmin = q_lo, xmax = q_hi), orientation = "y",
                width = 0.24, colour = paper_palette["vermillion"],
                linewidth = lw(0.8)) +
  geom_point(data = m1_pts, aes(x = x, y = label, colour = series, shape = series),
             size = 2.5, inherit.aes = FALSE) +
  geom_text(aes(x = 12.5, label = ratio_lbl),
            hjust = 0, size = fs(7.8), colour = paper_axis_colour) +
  scale_x_log10(
    breaks = c(0.15, 0.3, 0.5, 1, 2, 5, 10),
    labels = c("0.15", "0.3", "0.5", "1", "2", "5", "10")
  ) +
  coord_cartesian(xlim = c(0.13, 24), clip = "off") +
  scale_y_discrete(expand = expansion(mult = c(0.05, 0.09))) +
  scale_colour_manual(name = NULL, values = c(
    "Model volatility"                 = unname(paper_palette["blue"]),
    "Distributional bound (95% BB CI)" = unname(paper_palette["vermillion"])
  )) +
  scale_shape_manual(name = NULL, values = c(
    "Model volatility"                 = 16,
    "Distributional bound (95% BB CI)" = 18
  )) +
  labs(
    x = "Monthly SDF volatility, sd(m) / E[m] (log scale)",
    y = NULL
  ) +
  theme(
    panel.grid.major.y = element_blank(),
    panel.grid.major.x = element_line(colour = paper_grid_colour, linewidth = lw(0.35)),
    legend.position = "top",
    legend.justification = c(0, 0.5),
    legend.direction = "horizontal",
    legend.margin = margin(b = 2),
    plot.margin = margin(4, 14, 4, 4)
  )

save_fig(p_fig1, "figures/fig1_jkp_model_tests", target = "full", width = 6.5, height = 4.2)

# ------------------------------------------------------------------------------
# Figure 2: Within-Family Admissible Frontier in (Skewness, Volatility) Space
# ------------------------------------------------------------------------------
fr2 <- copy(fr_dt)
fr2[, shape := factor(shape, levels = c("Two-State Disaster", "Gamma", "Lognormal"))]

ov_spec <- data.table(
  model     = c("Bansal-Yaron (2004) LRR", "Loss Aversion (50%, lam=3.00)",
                "Disapp. Aversion (16%, lam=3.5)", "Intermediary (p=10%, eta=3.0)"),
  short_lbl = c("Bansal-Yaron LRR", "Loss aversion (3.0)",
                "Disapp. aversion", "Intermediary (10%)"),
  dx        = c(0.16, 0.16, 0.16, 0.0),
  dy        = c(0.0,  -0.02, -0.10, -0.14),
  hj        = c(0,    0,     0,     0.5)
)
mod_ov <- merge(mod_dt[, .(model, model_skew, model_vol)], ov_spec, by = "model")

shape_cols <- c(
  "Two-State Disaster" = unname(paper_palette["vermillion"]),
  "Gamma"              = unname(paper_palette["blue"]),
  "Lognormal"          = unname(paper_palette["green"])
)
shape_ltys <- c(
  "Two-State Disaster" = "solid",
  "Gamma"              = "52",
  "Lognormal"          = "13"
)
ends_fr <- fr2[skewness == max(skewness)]

p_fig2 <- ggplot(fr2, aes(x = skewness, y = req_vol, colour = shape, fill = shape, linetype = shape)) +
  band(aes(ymin = bb_lo, ymax = bb_hi)) +
  geom_line(linewidth = lw(1.25)) +
  ref_line(y = hj_pos_val) +
  annotate("text", x = 8.15, y = hj_pos_val, label = sprintf("Nonneg. HJ (%.2f)", hj_pos_val),
           hjust = 0, vjust = 0.5, colour = paper_ref_colour, size = fs(8)) +
  geom_text(data = ends_fr, aes(x = 8.15, y = req_vol, label = shape, colour = shape),
            hjust = 0, vjust = 0.5, size = fs(8.2), show.legend = FALSE, inherit.aes = FALSE) +
  geom_point(data = mod_ov, aes(x = model_skew, y = model_vol),
             colour = paper_palette["ink"], size = 2.0, shape = 16, inherit.aes = FALSE) +
  geom_text(data = mod_ov, aes(x = model_skew + dx, y = model_vol + dy,
                               label = short_lbl, hjust = hj),
            colour = paper_palette["ink"], size = fs(7.6), inherit.aes = FALSE) +
  annotate("text", x = 5.4, y = 0.14, label = "Inadmissible within family",
           colour = paper_ref_colour, size = fs(8), fontface = "italic") +
  annotate("text", x = 2.1, y = 2.55, label = "Satisfies pricing bound above curve",
           colour = paper_ref_colour, size = fs(8), fontface = "italic") +
  scale_colour_manual(values = shape_cols) +
  scale_fill_manual(values = shape_cols) +
  scale_linetype_manual(values = shape_ltys) +
  scale_x_continuous(breaks = seq(0, 8, by = 2), expand = c(0.02, 0)) +
  scale_y_continuous(breaks = seq(0, 3.0, by = 0.5), expand = c(0.02, 0)) +
  coord_cartesian(xlim = c(0, 8.0), ylim = c(0, 3.02), clip = "off") +
  guides(colour = "none", fill = "none", linetype = "none") +
  labs(
    x = "SDF skewness",
    y = "Minimum required monthly SDF volatility, sd(m) / E[m]"
  ) +
  theme(
    plot.margin = margin(6, 102, 6, 4)
  )

save_fig(p_fig2, "figures/fig2_jkp_admissible_frontier", target = "full", width = 6.5, height = 3.9)

# ------------------------------------------------------------------------------
# Figure 3 (Two-Panel Tall): A. Exact Upper Superquantile Bound & B. Weights
# ------------------------------------------------------------------------------
p3a <- ggplot(lor_dt, aes(x = tail_p * 100, y = min_es_m)) +
  band(aes(ymin = bb_lo, ymax = bb_hi), fill = paper_palette["blue"]) +
  geom_line(colour = paper_palette["blue"], linewidth = lw(1.25)) +
  geom_point(colour = paper_palette["blue"], size = 1.8) +
  ref_line(y = 1.0) +
  annotate("text", x = 49.5, y = 1.04, label = "Risk-neutral (E[m] = 1)",
           hjust = 1, vjust = 0, colour = paper_ref_colour, size = fs(7.8)) +
  scale_x_continuous(breaks = c(1, 10, 20, 30, 40, 50),
                     labels = lab_percent(digits = 0), expand = c(0.02, 0)) +
  scale_y_continuous(breaks = seq(1.0, 2.2, by = 0.2), limits = c(0.95, 2.22)) +
  panel_label("A. Model-free lower bound on upper superquantile ES+_p(m)") +
  labs(
    x = "Top probability mass p",
    y = "Min ES+_p(m)  (E[m] = 1)"
  )

w_comp <- wt_dt[portfolio %in% c("HJ Tangency", "Barro (g=5, b=35%)")]
w_wide <- dcast(w_comp, factor ~ portfolio, value.var = "weight")
setnames(w_wide, c("HJ Tangency", "Barro (g=5, b=35%)"), c("w_hj", "w_dis"))
w_wide[, diff := w_dis - w_hj]

pretty_fac <- c(
  "Market"              = "Market",
  "accruals"            = "Accruals",
  "debt_issuance"       = "Debt issuance",
  "investment"          = "Investment",
  "low_leverage"        = "Low leverage",
  "low_risk"            = "Low risk",
  "momentum"            = "Momentum",
  "profit_growth"       = "Profit growth",
  "profitability"       = "Profitability",
  "quality"             = "Quality",
  "seasonality"         = "Seasonality",
  "short_term_reversal" = "Short-term reversal",
  "size"                = "Size",
  "value"               = "Value"
)
w_wide[, fac_lbl := pretty_fac[factor]]
setorder(w_wide, diff)
w_wide[, fac_lbl := factor(fac_lbl, levels = fac_lbl)]

w_pts <- rbindlist(list(
  w_wide[, .(fac_lbl, weight = w_hj,  series = "HJ tangency (SR = 0.74, skew = +0.34)")],
  w_wide[, .(fac_lbl, weight = w_dis, series = "Disaster-rejecting (SR = 0.72, skew = +0.46)")]
))
w_pts[, series := factor(series, levels = c(
  "HJ tangency (SR = 0.74, skew = +0.34)",
  "Disaster-rejecting (SR = 0.72, skew = +0.46)"
))]

p3b <- ggplot(w_wide, aes(y = fac_lbl)) +
  ref_line(x = 0) +
  geom_segment(aes(x = w_hj, xend = w_dis, yend = fac_lbl),
               colour = "#BDBDBD", linewidth = lw(0.9)) +
  geom_point(data = w_pts, aes(x = weight, y = fac_lbl, colour = series, shape = series),
             size = 2.3, inherit.aes = FALSE) +
  scale_colour_manual(name = NULL, values = c(
    "HJ tangency (SR = 0.74, skew = +0.34)"        = "#7F7F7F",
    "Disaster-rejecting (SR = 0.72, skew = +0.46)" = unname(paper_palette["vermillion"])
  )) +
  scale_shape_manual(name = NULL, values = c(
    "HJ tangency (SR = 0.74, skew = +0.34)"        = 16,
    "Disaster-rejecting (SR = 0.72, skew = +0.46)" = 17
  )) +
  scale_x_continuous(breaks = seq(-0.05, 0.25, by = 0.05),
                     labels = lab_percent(digits = 0, scale = 100),
                     limits = c(-0.07, 0.23)) +
  panel_label("B. Normalized L1 weights across the 14 JKP US factors") +
  labs(
    x = "Normalized portfolio weight",
    y = NULL
  ) +
  theme(
    panel.grid.major.y = element_blank(),
    panel.grid.major.x = element_line(colour = paper_grid_colour, linewidth = lw(0.35)),
    legend.position = "top",
    legend.justification = c(0, 0.5),
    legend.direction = "horizontal",
    legend.margin = margin(b = 2)
  )

p_fig3 <- p3a / p3b + plot_layout(heights = c(1.0, 1.35))
save_fig(p_fig3, "figures/fig3_jkp_tail_and_weights", target = "tall", width = 6.5, height = 6.0)

cat("Saved all three revised figures (PDF + 300 dpi PNG) in figures/.\n")
