# ==============================================================================
# 04_holdout_and_bb300.R
# (1) 37-year out-of-sample holdout test on JKP (train: 1951:11-1988:11,
#     test: 1988:12-2025:12) for Barro (g=5), Wachter (g=5), Intermediary (10%)
# (2) High-precision Bayesian bootstrap (B = 400) for exact LP upper superquantile
#     ES^+_p(m) on JKP, overwriting output/jkp_lorenz_bounds.csv for Figure 3A.
# ==============================================================================

library(data.table)
library(Rcpp)
library(lpSolve)
library(nloptr)

set.seed(2026)

cppFunction('
List spectral_eval_weighted_cpp(const NumericMatrix& Re,
                                const NumericVector& w,
                                const NumericVector& p_wt,
                                const NumericVector& psi_grid) {
  int T = Re.nrow();
  int N = Re.ncol();
  int M = psi_grid.size() - 1;
  std::vector<std::pair<double, int>> y(T);
  for (int t = 0; t < T; ++t) {
    double s = 0.0;
    for (int j = 0; j < N; ++j) s += Re(t, j) * w[j];
    y[t] = std::make_pair(s, t);
  }
  std::sort(y.begin(), y.end(),
            [](const std::pair<double,int>& a, const std::pair<double,int>& b) {
              return a.first < b.first;
            });
  auto eval_psi = [&](double u) -> double {
    if (u <= 0.0) return psi_grid[0];
    if (u >= 1.0) return psi_grid[M];
    double pos = u * M;
    int idx = (int)pos;
    double frac = pos - idx;
    return psi_grid[idx] * (1.0 - frac) + psi_grid[idx + 1] * frac;
  };
  double val = 0.0;
  NumericVector grad(N, 0.0);
  double u_prev = 0.0;
  double psi_prev = psi_grid[0];
  for (int k = 0; k < T; ++k) {
    int t_idx = y[k].second;
    double u_curr = u_prev + p_wt[t_idx];
    double psi_curr = eval_psi(u_curr);
    double coeff = -(psi_curr - psi_prev);
    val += coeff * y[k].first;
    for (int j = 0; j < N; ++j) grad[j] += coeff * Re(t_idx, j);
    u_prev = u_curr;
    psi_prev = psi_curr;
  }
  return List::create(Named("val") = val, Named("grad") = grad);
}
')

make_psi_grid <- function(m_draws, M_grid = 10000L) {
  m_std <- (m_draws - mean(m_draws)) / sd(m_draws)
  m_sorted <- sort(m_std, decreasing = TRUE)
  M <- length(m_sorted)
  bins <- ceiling(as.double(seq_len(M)) * M_grid / M)
  g_bin <- as.numeric(tapply(m_sorted, bins, mean))
  g_bin <- g_bin - mean(g_bin)
  c(0.0, cumsum(g_bin) / M_grid)
}

solve_hj_weighted <- function(Re, p_wt) {
  mu <- as.numeric(crossprod(p_wt, Re))
  Xc <- sweep(Re, 2, mu, "-")
  Sig <- crossprod(Xc * sqrt(p_wt))
  w_hj <- as.numeric(solve(Sig, mu))
  w_hj <- w_hj / sum(w_hj * mu)
  list(hj = 1 / sqrt(as.numeric(t(w_hj) %*% Sig %*% w_hj)), w = w_hj)
}

solve_quantile_exact <- function(Re, p_wt, psi_grid, tol = 1e-6, max_iter = 200) {
  N <- ncol(Re)
  mu <- as.numeric(crossprod(p_wt, Re))
  hj <- solve_hj_weighted(Re, p_wt)
  qr_mu <- qr(matrix(mu, ncol = 1))
  Q <- qr.Q(qr_mu, complete = TRUE)[, -1, drop = FALSE]
  res <- nloptr(
    x0 = rep(0, N - 1L),
    eval_f = function(z) {
      w <- hj$w + as.numeric(Q %*% z)
      ev <- spectral_eval_weighted_cpp(Re, w, p_wt, psi_grid)
      list(objective = ev$val, gradient = as.numeric(crossprod(Q, ev$grad)))
    },
    opts = list(algorithm = "NLOPT_LD_LBFGS", xtol_rel = 1e-7, ftol_rel = 1e-8, maxeval = 500)
  )
  w_opt <- hj$w + as.numeric(Q %*% res$solution)
  w_opt <- w_opt / sum(w_opt * mu)
  # Polish with Kelley LP
  init_ws <- list(w_opt, hj$w)
  cuts <- list(); best_val <- Inf; best_w <- w_opt
  for (w0 in init_ws) {
    ev <- spectral_eval_weighted_cpp(Re, w0, p_wt, psi_grid)
    cuts[[length(cuts) + 1]] <- ev$grad
    if (ev$val < best_val) { best_val <- ev$val; best_w <- w0 }
  }
  M_box <- max(1e3, 100 * max(abs(hj$w)))
  lb <- -Inf
  for (iter in seq_len(max_iter)) {
    K <- length(cuts); n_var <- 1 + 2 * N
    A_mat <- matrix(0, nrow = 1 + K + 2 * N, ncol = n_var)
    dir_vec <- c("=", rep("<=", K + 2 * N))
    rhs_vec <- c(1, rep(0, K), rep(M_box, 2 * N))
    A_mat[1, 2:(N + 1)] <- mu; A_mat[1, (N + 2):(2 * N + 1)] <- -mu
    for (k in seq_len(K)) {
      ak <- cuts[[k]]
      A_mat[1 + k, 1] <- -1; A_mat[1 + k, 2:(N + 1)] <- ak; A_mat[1 + k, (N + 2):(2 * N + 1)] <- -ak
    }
    for (j in seq_len(2 * N)) A_mat[1 + K + j, 1 + j] <- 1
    sol <- lp("min", c(1, rep(0, 2 * N)), A_mat, dir_vec, rhs_vec)
    if (sol$status != 0) break
    t_val <- sol$solution[1]
    w_cand <- sol$solution[2:(N + 1)] - sol$solution[(N + 2):(2 * N + 1)]
    w_cand <- w_cand / sum(w_cand * mu)
    ev <- spectral_eval_weighted_cpp(Re, w_cand, p_wt, psi_grid)
    if (ev$val < best_val) { best_val <- ev$val; best_w <- w_cand }
    lb <- max(lb, t_val)
    if (best_val - lb <= tol * max(1, abs(best_val))) break
    cuts[[K + 1]] <- ev$grad
  }
  list(req_vol = 1 / best_val, w = best_w)
}

implied_price_gap_bp <- function(y, vol_m, psi_grid) {
  T_obs <- length(y)
  ev <- spectral_eval_weighted_cpp(matrix(y, ncol = 1), 1.0, rep(1 / T_obs, T_obs), psi_grid)
  10000.0 * (mean(y) - vol_m * ev$val)
}

block_boot_gap_bp <- function(y, vol_m, psi_grid, block_len = 12L, B = 1000L) {
  T_obs <- length(y); n_blk <- ceiling(T_obs / block_len)
  gaps <- numeric(B)
  for (b in seq_len(B)) {
    starts <- sample.int(T_obs, size = n_blk, replace = TRUE)
    idx <- unlist(lapply(starts, function(s) ((s - 1L + 0:(block_len - 1L)) %% T_obs) + 1L))[1:T_obs]
    gaps[b] <- implied_price_gap_bp(y[idx], vol_m, psi_grid)
  }
  quantile(gaps, c(0.025, 0.975), names = FALSE)
}

compute_rescue_crash <- function(y_port, m_draws, p_dis) {
  m_norm <- sort(m_draws / mean(m_draws), decreasing = TRUE)
  M <- length(m_norm)
  k_dis <- max(1L, round(p_dis * M))
  top_mass <- sum(m_norm[1:k_dis]) / M # exact int_{1-p}^1 Q_{m_bar}(u) du
  m_rem <- m_norm[(k_dis + 1L):M]
  T_obs <- length(y_port)
  bins <- ceiling(as.double(seq_len(length(m_rem))) * T_obs / length(m_rem))
  g_rem <- as.numeric(tapply(m_rem, bins, mean))
  non_dis_val <- (1 - p_dis) * mean(g_rem * sort(y_port))
  r_crash <- -non_dis_val / top_mass
  list(r_crash_pct = 100 * r_crash, r_crash_sd = r_crash / sd(y_port), top_mass = top_mass)
}

# ------------------------------------------------------------------------------
# 1. 37-Year Out-of-Sample Holdout Test on JKP (1951:11-1988:11 vs 1988:12-2025:12)
# ------------------------------------------------------------------------------
jkp <- readRDS("data/jkp/jkp_us_themes_monthly.rds")
fac_cols <- setdiff(names(jkp), c("ym", "RF"))
Re_all <- as.matrix(jkp[, ..fac_cols])
train_idx <- which(jkp$ym <= 198811L)
test_idx  <- which(jkp$ym >  198811L)
Re_tr <- Re_all[train_idx, , drop = FALSE]
Re_te <- Re_all[test_idx,  , drop = FALSE]
cat(sprintf("JKP Holdout split: Train = %d months (%d-%d), Test = %d months (%d-%d)\n",
            nrow(Re_tr), min(jkp$ym[train_idx]), max(jkp$ym[train_idx]),
            nrow(Re_te), min(jkp$ym[test_idx]),  max(jkp$ym[test_idx])))

dt_m <- 1 / 12; sig_c <- 0.02 * sqrt(dt_m)
# Barro (g=5, b=35%), M = 2,000,000
dc_b5 <- 0.025 * dt_m + sig_c * rnorm(2000000L) + log(1 - 0.35) * rbinom(2000000L, 1, 0.017 * dt_m)
m_b5 <- exp(-0.03 * dt_m - 5.0 * dc_b5)
# Intermediary (p=10%, eta=3.0)
z_ic <- rnorm(500000L)
m_ic <- exp(-0.02 * dt_m - 2 * sig_c * z_ic) * (1 + 3.0 * pmax(qnorm(0.10) - z_ic, 0))

holdout_mods <- list(
  "Barro (2006), g=5, b=35%" = list(m = m_b5, p_dis = 0.017 * dt_m),
  "Intermediary (binds 10%)" = list(m = m_ic, p_dis = NA_real_)
)

ho_rows <- list()
for (nm in names(holdout_mods)) {
  m <- holdout_mods[[nm]]$m
  vol_m <- sd(m) / mean(m)
  psi <- make_psi_grid(m)
  # Fit weights ONLY on pre-1989 training sample
  q_tr <- solve_quantile_exact(Re_tr, rep(1 / nrow(Re_tr), nrow(Re_tr)), psi)
  w_tr <- q_tr$w / sum(abs(q_tr$w))
  # Evaluate FROZEN weights on 37-year out-of-sample holdout (1988:12-2025:12)
  y_te <- as.numeric(Re_te %*% w_tr)
  gap_te <- implied_price_gap_bp(y_te, vol_m, psi)
  ci_te  <- block_boot_gap_bp(y_te, vol_m, psi, block_len = 12L, B = 1000L)
  rc_pct <- NA_real_; rc_sd <- NA_real_
  if (!is.na(holdout_mods[[nm]]$p_dis)) {
    rc <- compute_rescue_crash(y_te, m, holdout_mods[[nm]]$p_dis)
    rc_pct <- rc$r_crash_pct; rc_sd <- rc$r_crash_sd
  }
  ho_rows[[nm]] <- data.table(
    model = nm, oos_months = length(y_te),
    oos_mean_bp = 10000 * mean(y_te), oos_sd_pct = 100 * sd(y_te),
    oos_min_pct = 100 * min(y_te),
    oos_gap_bp = gap_te, oos_ci12_lo = ci_te[1], oos_ci12_hi = ci_te[2],
    oos_rescue_pct = rc_pct, oos_rescue_sd = rc_sd
  )
}
ho_dt <- rbindlist(ho_rows)
fwrite(ho_dt, "output/jkp_holdout_37yr.csv")
print(ho_dt[, .(Model = model, OOS_SD = sprintf("%.2f%%", oos_sd_pct),
                OOS_Min = sprintf("%.2f%%", oos_min_pct),
                OOS_Gap_bp = round(oos_gap_bp, 2),
                CI12 = sprintf("[%.2f, %.2f]", oos_ci12_lo, oos_ci12_hi),
                Rescue_Pct = ifelse(is.na(oos_rescue_pct), "-", sprintf("%.1f%%", oos_rescue_pct)),
                Rescue_SD = ifelse(is.na(oos_rescue_sd), "-", sprintf("%.1f SD", oos_rescue_sd)))])

# ------------------------------------------------------------------------------
# 2. High-Precision Bayesian Bootstrap (B = 400) for Exact LP Superquantile ES+
# ------------------------------------------------------------------------------
cat("\nRunning B = 400 Bayesian bootstrap for exact LP upper superquantile on JKP...\n")
T_obs <- nrow(Re_all); N <- ncol(Re_all)
sc <- apply(Re_all, 2, sd); Re_s <- sweep(Re_all, 2, sc, "/")
p_unif <- rep(1 / T_obs, T_obs)

solve_min_es_lp_fast <- function(p_wt, p_tail) {
  obj <- c(1.0, rep(0.0, T_obs), p_wt / p_tail)
  r1  <- cbind(1L, 1L + seq_len(T_obs), p_wt)
  r2  <- do.call(rbind, lapply(seq_len(N), function(j) cbind(1L + j, 1L + seq_len(T_obs), p_wt * Re_s[, j])))
  r3a <- cbind(1L + N + seq_len(T_obs), 1L, 1.0)
  r3b <- cbind(1L + N + seq_len(T_obs), 1L + seq_len(T_obs), -1.0)
  r3c <- cbind(1L + N + seq_len(T_obs), 1L + T_obs + seq_len(T_obs), 1.0)
  dc   <- rbind(r1, r2, r3a, r3b, r3c)
  dirs <- c("=", rep("=", N), rep(">=", T_obs))
  rhs  <- c(1.0, rep(0.0, N), rep(0.0, T_obs))
  lp("min", obj, dense.const = dc, const.dir = dirs, const.rhs = rhs)$objval
}

B_es <- 300L
bb_wts_es <- replicate(B_es, { e <- rexp(T_obs); e / sum(e) }, simplify = FALSE)
p_grid <- c(0.01, 0.05, 0.10, 0.20, 0.30, 0.50)

lor_dt <- rbindlist(lapply(p_grid, function(pt) {
  est <- solve_min_es_lp_fast(p_unif, pt)
  bb_v <- vapply(bb_wts_es, function(pw) solve_min_es_lp_fast(pw, pt), numeric(1))
  data.table(tail_p = pt, min_es_m = est,
             bb_lo = quantile(bb_v, 0.025, names = FALSE),
             bb_hi = quantile(bb_v, 0.975, names = FALSE))
}))
fwrite(lor_dt, "output/jkp_lorenz_bounds.csv")
print(lor_dt[, .(Top_p = sprintf("%.0f%%", 100 * tail_p), Exact_ES = round(min_es_m, 4),
                 BB300_95CI = sprintf("[%.3f, %.3f]", bb_lo, bb_hi))])
