# ==============================================================================
# 02_run_jkp_analysis.R
# Revised empirical pipeline addressing all referee checks:
#   1. Exact Nonnegative HJ bound (m >= 0) alongside unconstrained HJ
#   2. Exact LP solver for upper superquantile ES^+_p(m) = (1/p) int_{1-p}^1 G^-1(u) du
#   3. High-precision unified SDF simulations (M = 2,000,000 for rare disasters)
#      shared identically across JKP and Kenneth French tables
#   4. Implied minimum pricing errors (bp/month) + 12-month block-bootstrap CIs
#   5. Peso-problem "rescue crash" calculation for rare-disaster SDFs
#   6. Transparent Kenneth French 6-factor two-point SDF example (0.61 / 1.39)
# ==============================================================================

library(data.table)
library(Rcpp)
library(lpSolve)
library(nloptr)

dir.create("output", recursive = TRUE, showWarnings = FALSE)
set.seed(2026)

# ------------------------------------------------------------------------------
# 1. Fast Rcpp kernel for exact weighted spectral risk D_{G,p}(w) and gradient
# ------------------------------------------------------------------------------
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

# ------------------------------------------------------------------------------
# 2. Exact Solvers (HJ, Nonnegative HJ, BCZ, Distributional Bound, Exact ES+ LP)
# ------------------------------------------------------------------------------
make_psi_grid <- function(m_draws, M_grid = 10000L) {
  m_std <- (m_draws - mean(m_draws)) / sd(m_draws)
  m_sorted <- sort(m_std, decreasing = TRUE)
  M <- length(m_sorted)
  bins <- ceiling(as.double(seq_len(M)) * M_grid / M)
  g_bin <- as.numeric(tapply(m_sorted, bins, mean))
  g_bin <- g_bin - mean(g_bin)
  c(0.0, cumsum(g_bin) / M_grid)
}

rdirichlet_bb <- function(T_obs) {
  e <- rexp(T_obs, rate = 1.0)
  e / sum(e)
}

skew_fn <- function(z) mean(((z - mean(z)) / sd(z))^3)

# Unconstrained HJ bound
solve_hj_weighted <- function(Re, p_wt) {
  mu <- as.numeric(crossprod(p_wt, Re))
  Xc <- sweep(Re, 2, mu, "-")
  Sig <- crossprod(Xc * sqrt(p_wt))
  w_hj <- as.numeric(solve(Sig, mu))
  w_hj <- w_hj / sum(w_hj * mu)
  sr_max <- 1 / sqrt(as.numeric(t(w_hj) %*% Sig %*% w_hj))
  list(hj = sr_max, w = w_hj)
}

# Exact Nonnegative HJ bound (m >= 0) via C1 strictly concave dual
solve_hj_pos_weighted <- function(Re, p_wt) {
  N <- ncol(Re)
  sc <- apply(Re, 2, sd)
  Re_s <- sweep(Re, 2, sc, "/")
  obj_fn <- function(lam) {
    z <- pmax(lam[1] + as.numeric(Re_s %*% lam[-1]), 0.0)
    -(lam[1] - 0.5 * sum(p_wt * z^2))
  }
  grad_fn <- function(lam) {
    z <- pmax(lam[1] + as.numeric(Re_s %*% lam[-1]), 0.0)
    c(-(1.0 - sum(p_wt * z)), as.numeric(crossprod(p_wt * z, Re_s)))
  }
  res <- nloptr(
    x0 = c(1.0, rep(0.0, N)), eval_f = obj_fn, eval_grad_f = grad_fn,
    opts = list(algorithm = "NLOPT_LD_LBFGS", xtol_rel = 1e-12, ftol_rel = 1e-12, maxeval = 3000)
  )
  m_pos <- pmax(res$solution[1] + as.numeric(Re_s %*% res$solution[-1]), 0.0)
  sqrt(max(sum(p_wt * m_pos^2) - 1.0, 0.0))
}

# BCZ entropy bound on discounted excess returns (1 + w' Re / rf_gross > 0)
solve_bcz_entropy <- function(Re, rf_gross) {
  N <- ncol(Re)
  R_norm <- Re / rf_gross
  sc <- apply(R_norm, 2, sd)
  R_s <- sweep(R_norm, 2, sc, "/")
  obj_fn <- function(w) {
    gross <- 1 + as.numeric(R_s %*% w)
    if (any(gross <= 1e-9)) return(1e6)
    -mean(log(gross))
  }
  grad_fn <- function(w) {
    gross <- 1 + as.numeric(R_s %*% w)
    if (any(gross <= 1e-9)) return(rep(0, N))
    -as.numeric(colMeans(R_s / gross))
  }
  res <- nloptr(
    x0 = rep(0, N), eval_f = obj_fn, eval_grad_f = grad_fn,
    opts = list(algorithm = "NLOPT_LD_LBFGS", xtol_rel = 1e-11, maxeval = 3000)
  )
  list(entropy = -res$objective, w = res$solution / sc)
}

# Fast unconstrained L-BFGS on w'mu = 1 using exact Rcpp gradient
solve_quantile_fast <- function(Re, p_wt, psi_grid, w_init = NULL) {
  N <- ncol(Re)
  mu <- as.numeric(crossprod(p_wt, Re))
  if (N == 1) {
    if (mu[1] <= 0) return(list(req_vol = 0, w = 0, val = Inf))
    w_opt <- 1 / mu[1]
    ev <- spectral_eval_weighted_cpp(Re, w_opt, p_wt, psi_grid)
    return(list(req_vol = 1 / ev$val, w = w_opt, val = ev$val))
  }
  hj <- solve_hj_weighted(Re, p_wt)
  w0 <- if (is.null(w_init)) hj$w else (w_init / sum(w_init * mu))
  qr_mu <- qr(matrix(mu, ncol = 1))
  Q <- qr.Q(qr_mu, complete = TRUE)[, -1, drop = FALSE]
  eval_fg <- function(z) {
    w <- w0 + as.numeric(Q %*% z)
    ev <- spectral_eval_weighted_cpp(Re, w, p_wt, psi_grid)
    list(objective = ev$val, gradient = as.numeric(crossprod(Q, ev$grad)))
  }
  res <- nloptr(
    x0 = rep(0, N - 1L), eval_f = eval_fg,
    opts = list(algorithm = "NLOPT_LD_LBFGS", xtol_rel = 1e-6, ftol_rel = 1e-7, maxeval = 400)
  )
  w_opt <- w0 + as.numeric(Q %*% res$solution)
  w_opt <- w_opt / sum(w_opt * mu)
  val_opt <- spectral_eval_weighted_cpp(Re, w_opt, p_wt, psi_grid)$val
  list(req_vol = 1 / val_opt, w = w_opt, val = val_opt)
}

# Certified Kelley LP refinement for point estimates (max_iter = 450, records achieved gap)
solve_quantile_exact <- function(Re, p_wt, psi_grid, tol = 1e-5, max_iter = 450) {
  f_res <- solve_quantile_fast(Re, p_wt, psi_grid)
  N <- ncol(Re)
  if (N == 1) return(c(f_res, list(gap = 0, rel_gap = 0, iters = 1L)))
  mu <- as.numeric(crossprod(p_wt, Re))
  hj <- solve_hj_weighted(Re, p_wt)
  init_ws <- list(f_res$w, hj$w)
  for (j in seq_len(N)) {
    if (abs(mu[j]) > 1e-10) {
      ej <- rep(0, N); ej[j] <- 1 / mu[j]
      init_ws[[length(init_ws) + 1]] <- ej
    }
  }
  cuts <- list(); best_val <- Inf; best_w <- f_res$w
  for (w0 in init_ws) {
    ev <- spectral_eval_weighted_cpp(Re, w0, p_wt, psi_grid)
    cuts[[length(cuts) + 1]] <- ev$grad
    if (ev$val < best_val) { best_val <- ev$val; best_w <- w0 }
  }
  M_box <- max(1e3, 100 * max(abs(hj$w)))
  lb <- -Inf
  iters_used <- max_iter
  for (iter in seq_len(max_iter)) {
    K <- length(cuts)
    n_var <- 1 + 2 * N
    A_mat <- matrix(0, nrow = 1 + K + 2 * N, ncol = n_var)
    dir_vec <- c("=", rep("<=", K + 2 * N))
    rhs_vec <- c(1, rep(0, K), rep(M_box, 2 * N))
    A_mat[1, 2:(N + 1)] <- mu
    A_mat[1, (N + 2):(2 * N + 1)] <- -mu
    for (k in seq_len(K)) {
      ak <- cuts[[k]]
      A_mat[1 + k, 1] <- -1
      A_mat[1 + k, 2:(N + 1)] <- ak
      A_mat[1 + k, (N + 2):(2 * N + 1)] <- -ak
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
    if (best_val - lb <= tol * max(1, abs(best_val))) {
      iters_used <- iter
      break
    }
    cuts[[K + 1]] <- ev$grad
  }
  list(req_vol = 1 / best_val, w = best_w, val = best_val,
       gap = best_val - lb, rel_gap = (best_val - lb) / max(1e-12, abs(best_val)),
       iters = iters_used)
}

# EXACT Primal LP for Upper Superquantile ES^+_p(m) = (1/p) int_{1-p}^1 G^-1(u) du
solve_min_es_lp <- function(Re, p_wt, p_tail) {
  T_obs <- nrow(Re)
  N <- ncol(Re)
  sc <- apply(Re, 2, sd)
  Re_s <- sweep(Re, 2, sc, "/")
  # Variables: [alpha, m_1..m_T, u_1..u_T], all >= 0
  obj <- c(1.0, rep(0.0, T_obs), p_wt / p_tail)
  r1  <- cbind(1L, 1L + seq_len(T_obs), p_wt)
  r2  <- do.call(rbind, lapply(seq_len(N), function(j) cbind(1L + j, 1L + seq_len(T_obs), p_wt * Re_s[, j])))
  r3a <- cbind(1L + N + seq_len(T_obs), 1L, 1.0)
  r3b <- cbind(1L + N + seq_len(T_obs), 1L + seq_len(T_obs), -1.0)
  r3c <- cbind(1L + N + seq_len(T_obs), 1L + T_obs + seq_len(T_obs), 1.0)
  dc   <- rbind(r1, r2, r3a, r3b, r3c)
  dirs <- c("=", rep("=", N), rep(">=", T_obs))
  rhs  <- c(1.0, rep(0.0, N), rep(0.0, T_obs))
  sol  <- lp("min", obj, dense.const = dc, const.dir = dirs, const.rhs = rhs)
  if (sol$status != 0) stop("Exact ES+ LP failed with status ", sol$status)
  sol$objval
}

# Implied minimum price gap E[m_bar * y] (in bp) for fixed portfolio returns y and standardized psi_grid
implied_price_gap_bp <- function(y, vol_m, psi_grid) {
  T_obs <- length(y)
  p_u <- rep(1 / T_obs, T_obs)
  ev <- spectral_eval_weighted_cpp(matrix(y, ncol = 1), 1.0, p_u, psi_grid)
  # E[m_bar * y] = E[y] - vol_m * D_{G}(y)
  10000.0 * (mean(y) - vol_m * ev$val)
}

# Circular 12-month block bootstrap CI for fixed portfolio implied price gap (bp)
block_boot_gap_bp <- function(y, vol_m, psi_grid, block_len = 12L, B = 500L) {
  T_obs <- length(y)
  n_blk <- ceiling(T_obs / block_len)
  gaps <- numeric(B)
  for (b in seq_len(B)) {
    starts <- sample.int(T_obs, size = n_blk, replace = TRUE)
    idx <- unlist(lapply(starts, function(s) ((s - 1L + 0:(block_len - 1L)) %% T_obs) + 1L))[1:T_obs]
    gaps[b] <- implied_price_gap_bp(y[idx], vol_m, psi_grid)
  }
  quantile(gaps, c(0.025, 0.975), names = FALSE)
}

# Peso-problem "rescue crash": minimum unobserved monthly crash return r_crash*
# in a missing disaster state of probability p_dis needed to bring implied price to 0
compute_rescue_crash <- function(y_port, m_draws, p_dis) {
  m_norm <- sort(m_draws / mean(m_draws), decreasing = TRUE) # G^{-1}(1-u) normalized to E[m]=1
  M <- length(m_norm)
  k_dis <- max(1L, round(p_dis * M))
  m_dis_mean <- mean(m_norm[1:k_dis])
  # Remaining (1 - p_dis) SDF quantiles matched against observed portfolio returns y_port
  m_rem <- m_norm[(k_dis + 1L):M]
  T_obs <- length(y_port)
  bins <- ceiling(as.double(seq_len(length(m_rem))) * T_obs / length(m_rem))
  g_rem <- as.numeric(tapply(m_rem, bins, mean))
  y_ord <- sort(y_port)
  non_dis_val <- (1 - p_dis) * mean(g_rem * y_ord)
  r_crash <- -non_dis_val / (p_dis * m_dis_mean)
  list(r_crash_pct = 100 * r_crash, r_crash_sd = r_crash / sd(y_port), m_dis_mean = m_dis_mean)
}

# ------------------------------------------------------------------------------
# 3. High-Precision Unified Monthly SDF Simulations (M = 2,000,000 for disasters)
# ------------------------------------------------------------------------------
cat("Simulating unified high-precision monthly SDF distributions...\n")
M_big <- 2000000L
M_std <- 300000L
dt_m  <- 1 / 12
sig_c <- 0.02 * sqrt(dt_m)

# Barro-Ursua (2008) / Wachter (2013) bounded empirical contraction histogram
bu_drops <- c(0.125, 0.175, 0.225, 0.275, 0.325, 0.375, 0.425, 0.475, 0.525, 0.575, 0.625)
bu_probs <- c(36, 21, 13, 8, 5, 4, 3, 2, 1, 1, 1); bu_probs <- bu_probs / sum(bu_probs)

sim_wachter <- function(g_w, recursive = TRUE, M_draw = M_big) {
  lam_bar <- 0.0355; kap <- 0.08; sig_l <- 0.067; rho_w <- 0.012
  z_vals <- log(1 - bu_drops)
  phi_z <- sum(bu_probs * (exp((1 - g_w) * z_vals) - 1))
  disc <- (kap + rho_w)^2 - 2 * sig_l^2 * phi_z
  if (recursive) {
    if (disc <= 0) stop(sprintf("Wachter recursive equilibrium does not exist at gamma = %g (disc = %.6f)", g_w, disc))
    b_w <- (kap + rho_w - sqrt(disc)) / (sig_l^2)
    cat(sprintf("Wachter (2013) recursive equilibrium (gamma=%g): phi_Z=%.4f, disc=%.5f > 0, b_w=%.4f\n",
                g_w, phi_z, disc, b_w))
  } else {
    b_w <- 0.0 # explicit time-additive CRRA kernel with stochastic disaster intensity
  }
  n_m <- M_draw + 5000L
  lam <- lam_bar; log_m <- numeric(n_m)
  e_c <- rnorm(n_m); e_l <- rnorm(n_m); u_j <- runif(n_m)
  z_d <- sample(z_vals, size = n_m, replace = TRUE, prob = bu_probs)
  for (t in seq_len(n_m)) {
    jump <- if (u_j[t] < lam * dt_m) z_d[t] else 0.0
    d_lam <- kap * (lam_bar - lam) * dt_m + sig_l * sqrt(max(lam, 1e-8) * dt_m) * e_l[t]
    lam_next <- max(lam + d_lam, 1e-6)
    log_m[t] <- -rho_w * dt_m - g_w * (0.025 * dt_m + sig_c * e_c[t] + jump) +
                (1 - g_w) * b_w * (lam_next - lam - kap * (lam_bar - lam) * dt_m)
    lam <- lam_next
  }
  exp(log_m[5001:n_m])
}

models <- list()
add_m <- function(family, label, m, p_dis = NA_real_) {
  models[[label]] <<- list(family = family, label = label, m = m, p_dis = p_dis)
}

# Rare disasters (2,000,000 draws each -> razor-stable moments)
for (g in c(5, 6)) {
  dc <- 0.025 * dt_m + sig_c * rnorm(M_big) + log(1 - 0.35) * rbinom(M_big, 1, 0.017 * dt_m)
  add_m("Rare Disaster", sprintf("Barro (g=%d, b=35%%)", g), exp(-0.03 * dt_m - g * dc), p_dis = 0.017 * dt_m)
}
# Exact admissible Wachter (2013) Table I recursive equilibrium (gamma = 3, disc > 0)
add_m("Rare Disaster", "Wachter (2013) Table I (g=3)", sim_wachter(3, recursive = TRUE), p_dis = 0.0355 * dt_m)
# Explicit time-additive CRRA kernel with stochastic disaster intensity (gamma = 5)
add_m("Rare Disaster", "Time-Add. Stoch. Dis. (g=5)", sim_wachter(5, recursive = FALSE), p_dis = 0.0355 * dt_m)

# Intermediary occasionally binding constraints
z_ic1 <- rnorm(M_std)
add_m("Intermediary", "Intermediary (p=5%, eta=3.5)",
      exp(-0.02 * dt_m - 2 * sig_c * z_ic1) * (1 + 3.5 * pmax(qnorm(0.05) - z_ic1, 0)))
z_ic2 <- rnorm(M_std)
add_m("Intermediary", "Intermediary (p=10%, eta=3.0)",
      exp(-0.02 * dt_m - 2 * sig_c * z_ic2) * (1 + 3.0 * pmax(qnorm(0.10) - z_ic2, 0)))

# Loss / Disappointment Aversion
z_la1 <- rnorm(M_std)
add_m("Loss/Disapp. Av.", "Loss Aversion (50%, lam=2.25)",
      exp(-0.02 * dt_m - 2 * (0.02 * dt_m + sig_c * z_la1)) * (1 + 1.25 * (z_la1 < 0)))
z_la2 <- rnorm(M_std)
add_m("Loss/Disapp. Av.", "Loss Aversion (50%, lam=3.00)",
      exp(-0.02 * dt_m - 2 * (0.02 * dt_m + sig_c * z_la2)) * (1 + 2.00 * (z_la2 < 0)))
z_da <- rnorm(M_std)
add_m("Loss/Disapp. Av.", "Disapp. Aversion (16%, lam=3.5)",
      exp(-0.02 * dt_m - 2 * (0.02 * dt_m + sig_c * z_da)) * (1 + 2.50 * (z_da < qnorm(0.16))))

# Truncated linear SDF
z_tr <- rnorm(M_std)
add_m("Truncated Linear", "Trunc. Linear (P0=5%)", pmax(qnorm(0.95) - z_tr, 0))

# Smooth benchmarks: Bansal-Yaron (2004) LRR & Campbell-Cochrane (1999) Habit
n_m <- M_std + 5000L
mu_c <- 0.0015; rho_x <- 0.979; phi_e <- 0.044
sig_bar <- 0.0078; nu1 <- 0.987; sig_w <- 0.23e-5
delta_by <- 0.998; gamma_by <- 10; psi_by <- 1.5
theta_by <- (1 - gamma_by) / (1 - 1 / psi_by); kappa1 <- 0.997
A1 <- (1 - 1 / psi_by) / (1 - kappa1 * rho_x)
# Exact Bansal and Yaron (2004, Appendix A, eq. A.6): A2 = -409.62
A2 <- 0.5 * ((theta_by - theta_by / psi_by)^2 + (theta_by * kappa1 * A1 * phi_e)^2) /
      (theta_by * (1 - kappa1 * nu1))
cat(sprintf("Bansal-Yaron (2004) exact coefficients: A1 = %.4f, A2 = %.2f\n", A1, A2))
log_m_by <- numeric(n_m); s2_cur <- sig_bar^2; x_cur <- 0
e_c <- rnorm(n_m); e_x <- rnorm(n_m); e_s <- rnorm(n_m)
for (t in seq_len(n_m)) {
  sig_t <- sqrt(max(s2_cur, 1e-10))
  x_next <- rho_x * x_cur + phi_e * sig_t * e_x[t]
  s2_next <- max(sig_bar^2 + nu1 * (s2_cur - sig_bar^2) + sig_w * e_s[t], 1e-10)
  log_m_by[t] <- log(delta_by) - (1 / psi_by) * (mu_c + x_cur) - gamma_by * sig_t * e_c[t] +
    (theta_by - 1) * kappa1 * A1 * (x_next - rho_x * x_cur) +
    (theta_by - 1) * (kappa1 * A2 * (s2_next - sig_bar^2) - A2 * (s2_cur - sig_bar^2))
  x_cur <- x_next; s2_cur <- s2_next
}
add_m("Smooth Benchmark", "Bansal-Yaron (2004) LRR", exp(log_m_by[5001:n_m]))

g_cc <- 0.0189 / 12; sig_cc <- 0.0150 / sqrt(12)
gamma_cc <- 2.0; phi_cc <- 0.87^(1 / 12); delta_cc <- 0.89^(1 / 12)
S_bar <- sig_cc * sqrt(gamma_cc / (1 - phi_cc))
s_bar <- log(S_bar); s_max <- s_bar + 0.5 * (1 - S_bar^2)
log_m_cc <- numeric(n_m); s_cur <- s_bar; eps_cc <- rnorm(n_m)
for (t in seq_len(n_m)) {
  lam <- if (s_cur <= s_max) (1 / S_bar) * sqrt(max(1 - 2 * (s_cur - s_bar), 0)) - 1 else 0
  v_t <- sig_cc * eps_cc[t]
  s_next <- (1 - phi_cc) * s_bar + phi_cc * s_cur + lam * v_t
  log_m_cc[t] <- log(delta_cc) - gamma_cc * (g_cc + v_t + s_next - s_cur)
  s_cur <- s_next
}
add_m("Smooth Benchmark", "Campbell-Cochrane (1999) Habit", exp(log_m_cc[5001:n_m]))

# ------------------------------------------------------------------------------
# 4. Load JKP US 14-Factor Cross-Section & Benchmarks
# ------------------------------------------------------------------------------
jkp <- readRDS("data/jkp/jkp_us_themes_monthly.rds")
fac_cols <- setdiff(names(jkp), c("ym", "RF"))
Re <- as.matrix(jkp[, ..fac_cols])
rf_gross <- 1 + jkp$RF
T_obs <- nrow(Re)
p_unif <- rep(1 / T_obs, T_obs)

hj_pt     <- solve_hj_weighted(Re, p_unif)
hj_pos_pt <- solve_hj_pos_weighted(Re, p_unif)
bcz_pt    <- solve_bcz_entropy(Re, rf_gross)

cat(sprintf("\nJKP US (N=%d, T=%d): HJ = %.4f | Nonneg HJ = %.4f | BCZ = %.5f\n",
            ncol(Re), T_obs, hj_pt$hj, hj_pos_pt, bcz_pt$entropy))

B_bb <- 80L
bb_wts <- replicate(B_bb, rdirichlet_bb(T_obs), simplify = FALSE)
hj_bb     <- vapply(bb_wts, function(pw) solve_hj_weighted(Re, pw)$hj, numeric(1))
hj_pos_bb <- vapply(bb_wts, function(pw) solve_hj_pos_weighted(Re, pw), numeric(1))

# ------------------------------------------------------------------------------
# 5. Part 1: Model Tests + Pricing Errors + Rescue Crashes on JKP (N=14)
# ------------------------------------------------------------------------------
cat("\nRunning Part 1: Model tests, pricing errors, and rescue crashes on JKP...\n")
mod_rows <- list(); wt_rows <- list(); peso_rows <- list()

w_hj_norm <- hj_pt$w / sum(abs(hj_pt$w))
ret_hj <- as.numeric(Re %*% w_hj_norm)
wt_rows[["HJ Tangency"]] <- data.table(
  portfolio = "HJ Tangency", factor = fac_cols, weight = w_hj_norm,
  port_sr = mean(ret_hj) / sd(ret_hj), port_skew = skew_fn(ret_hj)
)

for (nm in names(models)) {
  mod <- models[[nm]]
  m <- mod$m
  vol_m <- sd(m) / mean(m)
  skew_m <- skew_fn(m)
  ent_m <- if (any(m <= 0)) Inf else (log(mean(m)) - mean(log(m)))
  g_min_std <- (min(m) - mean(m)) / sd(m)
  psi <- make_psi_grid(m)

  q_pt <- solve_quantile_exact(Re, p_unif, psi, tol = 1e-5)
  q_bb <- vapply(bb_wts, function(pw) solve_quantile_fast(Re, pw, psi, w_init = q_pt$w)$req_vol, numeric(1))

  w_q_norm <- q_pt$w / sum(abs(q_pt$w))
  ret_q <- as.numeric(Re %*% w_q_norm)
  gap_bp <- implied_price_gap_bp(ret_q, vol_m, psi)
  gap_ci <- block_boot_gap_bp(ret_q, vol_m, psi, block_len = 12L, B = 400L)

  mod_rows[[nm]] <- data.table(
    family = mod$family, model = mod$label,
    model_vol = vol_m, model_skew = skew_m, model_ent = ent_m,
    hj_req = hj_pt$hj, hj_pos_req = hj_pos_pt, bcz_req = bcz_pt$entropy,
    q_req = q_pt$req_vol, q_lo = quantile(q_bb, 0.025, names = FALSE), q_hi = quantile(q_bb, 0.975, names = FALSE),
    ratio_vs_hj = q_pt$req_vol / hj_pt$hj,
    ratio_vs_hjpos = q_pt$req_vol / hj_pos_pt,
    rescale_pos = (1 + q_pt$req_vol * g_min_std >= 0),
    lp_gap = q_pt$gap, lp_rel_gap = q_pt$rel_gap, lp_iters = q_pt$iters,
    gap_bp = gap_bp, gap_bb12_lo = gap_ci[1], gap_bb12_hi = gap_ci[2],
    pass_HJ = vol_m >= hj_pt$hj, pass_HJpos = vol_m >= hj_pos_pt,
    pass_BCZ = ent_m >= bcz_pt$entropy, pass_D = vol_m >= q_pt$req_vol
  )

  wt_rows[[nm]] <- data.table(
    portfolio = nm, factor = fac_cols, weight = w_q_norm,
    port_sr = mean(ret_q) / sd(ret_q), port_skew = skew_fn(ret_q)
  )

  if (!is.na(mod$p_dis)) {
    rc <- compute_rescue_crash(ret_q, m, mod$p_dis)
    peso_rows[[nm]] <- data.table(
      dataset = "JKP 14 Factors", model = nm,
      p_dis_pct = 100 * mod$p_dis,
      m_dis_mean = rc$m_dis_mean,
      port_sd_pct = 100 * sd(ret_q),
      port_min_pct = 100 * min(ret_q),
      rescue_crash_pct = rc$r_crash_pct,
      rescue_crash_sd = rc$r_crash_sd
    )
  }
}

mod_dt <- rbindlist(mod_rows)
wt_dt  <- rbindlist(wt_rows)
fwrite(mod_dt, "output/jkp_model_tests.csv")
fwrite(wt_dt,  "output/jkp_rejecting_weights.csv")

print(mod_dt[, .(
  Model = model, ModVol = round(model_vol, 3), HJpos = round(hj_pos_req, 3),
  D_Req = round(q_req, 3), D_CI = sprintf("[%.2f, %.2f]", q_lo, q_hi),
  Gap_bp = round(gap_bp, 1), Gap_CI12 = sprintf("[%.1f, %.1f]", gap_bb12_lo, gap_bb12_hi),
  PosResc = rescale_pos
)])

# ------------------------------------------------------------------------------
# 6. Part 2A: EXACT LP Upper Superquantile Bound ES^+_p(m) on JKP
# ------------------------------------------------------------------------------
cat("\nRunning Part 2A: Exact LP Upper Superquantile Bound ES^+_p(m) on JKP...\n")
p_grid <- c(0.01, 0.05, 0.10, 0.20, 0.30, 0.50)
lor_dt <- rbindlist(lapply(p_grid, function(pt) {
  est <- solve_min_es_lp(Re, p_unif, pt)
  bb_v <- vapply(bb_wts[1:40], function(pw) solve_min_es_lp(Re, pw, pt), numeric(1))
  data.table(tail_p = pt, min_es_m = est,
             bb_lo = quantile(bb_v, 0.025, names = FALSE),
             bb_hi = quantile(bb_v, 0.975, names = FALSE))
}))
fwrite(lor_dt, "output/jkp_lorenz_bounds.csv")
print(lor_dt[, .(Top_p = sprintf("%.0f%%", 100 * tail_p), Exact_ES = round(min_es_m, 4),
                 BB_95CI = sprintf("[%.3f, %.3f]", bb_lo, bb_hi))])

# ------------------------------------------------------------------------------
# 7. Part 2B: Parametric Shape-Family Frontier in (Skewness, Volatility) Space
# ------------------------------------------------------------------------------
cat("\nRunning Part 2B: Parametric shape-family frontier on JKP...\n")
skew_grid <- c(0.0, 0.5, 1.0, 2.0, 3.0, 4.0, 6.0, 8.0)

# Exact analytical integrated quantiles Psi(u) = int_0^u G_std^-1(1 - s) ds (zero truncation!)
make_shape_psi <- function(shape_type, s, M_grid = 10000L) {
  u <- seq(0, 1, length.out = M_grid + 1L)
  if (shape_type == "Two-State Disaster") {
    p <- 0.5 * (1 - s / sqrt(s^2 + 4))
    g_H <- sqrt((1 - p) / p); g_L <- -sqrt(p / (1 - p))
    return(ifelse(u <= p, g_H * u, g_H * p + g_L * (u - p)))
  } else if (shape_type == "Gamma") {
    if (s <= 0.01) {
      # Standard normal: int_0^u Phi^-1(1 - t) dt = phi(Phi^-1(1 - u))
      psi <- ifelse(u == 0 | u == 1, 0.0, dnorm(qnorm(1 - u)))
      return(psi)
    }
    k <- 4.0 / (s^2)
    q_u <- qgamma(1 - u, shape = k, rate = 1)
    # int_0^u G^-1(1-t) dt = k * P(Gamma(k+1,1) >= q_u)
    psi <- sqrt(k) * (pgamma(q_u, shape = k + 1, rate = 1, lower.tail = FALSE) - u)
    psi[1] <- 0.0; psi[length(psi)] <- 0.0
    return(psi)
  } else {
    if (s <= 0.01) {
      psi <- ifelse(u == 0 | u == 1, 0.0, dnorm(qnorm(1 - u)))
      return(psi)
    }
    w_sol <- uniroot(function(w) (w + 2) * sqrt(w - 1) - s, c(1.00001, 100))$root
    sig <- sqrt(log(w_sol))
    # Exact lognormal integrated quantile: (Phi(sig - Phi^-1(1-u)) - u) / sqrt(exp(sig^2) - 1)
    psi <- ifelse(u == 0 | u == 1, 0.0, (pnorm(sig - qnorm(1 - u)) - u) / sqrt(w_sol - 1))
    return(psi)
  }
}

fr_rows <- list()
for (sh in c("Lognormal", "Gamma", "Two-State Disaster")) {
  for (sk in skew_grid) {
    psi <- make_shape_psi(sh, sk)
    pt_res <- solve_quantile_exact(Re, p_unif, psi, tol = 1e-5)
    bb_v <- vapply(bb_wts, function(pw) solve_quantile_fast(Re, pw, psi, w_init = pt_res$w)$req_vol, numeric(1))
    fr_rows[[length(fr_rows) + 1]] <- data.table(
      shape = sh, skewness = sk,
      req_vol = pt_res$req_vol,
      bb_lo = quantile(bb_v, 0.025, names = FALSE),
      bb_hi = quantile(bb_v, 0.975, names = FALSE),
      hj_pt = hj_pt$hj, hj_pos_pt = hj_pos_pt
    )
  }
}
fr_dt <- rbindlist(fr_rows)
fwrite(fr_dt, "output/jkp_skew_frontier.csv")

# ------------------------------------------------------------------------------
# 8. Part 3: Transparent Kenneth French 6-Factor Anchor & Triple Reversals
# ------------------------------------------------------------------------------
cat("\nRunning Part 3: Transparent Kenneth French 6-factor anchor & reversals...\n")
kf_mon <- readRDS("data/kf/kf_ff6_monthly.rds")
kf_ann <- readRDS("data/kf/kf_ff6_annual.rds")

Re_ff6 <- as.matrix(kf_mon[, .(`Mkt-RF`, SMB, HML, RMW, CMA, MOM)]) / (1 + kf_mon$RF)
T_kf <- nrow(Re_ff6)
p_kf <- rep(1 / T_kf, T_kf)

hj_ff6     <- solve_hj_weighted(Re_ff6, p_kf)$hj
hj_pos_ff6 <- solve_hj_pos_weighted(Re_ff6, p_kf)
bcz_ff6    <- solve_bcz_entropy(as.matrix(kf_mon[, .(`Mkt-RF`, SMB, HML, RMW, CMA, MOM)]), 1 + kf_mon$RF)$entropy

# Illustrative symmetric two-point SDF: M in {0.61, 1.39} with prob 0.5 / 0.5
psi_sym2 <- make_shape_psi("Two-State Disaster", 0.0)
d_sym2_ff6 <- solve_quantile_exact(Re_ff6, p_kf, psi_sym2, tol = 1e-6)
ew_port <- rowMeans(Re_ff6)
ew_gap  <- implied_price_gap_bp(ew_port, 0.39, psi_sym2)
ew_ci12 <- block_boot_gap_bp(ew_port, 0.39, psi_sym2, block_len = 12L, B = 1000L)

opt_port <- as.numeric(Re_ff6 %*% (d_sym2_ff6$w / sum(abs(d_sym2_ff6$w))))
opt_gap  <- implied_price_gap_bp(opt_port, 0.39, psi_sym2)
opt_ci12 <- block_boot_gap_bp(opt_port, 0.39, psi_sym2, block_len = 12L, B = 1000L)

cat(sprintf("KF FF6 (T=%d): HJ = %.4f | Nonneg HJ = %.4f | BCZ = %.5f\n", T_kf, hj_ff6, hj_pos_ff6, bcz_ff6))
cat(sprintf("Two-Point M in {0.61, 1.39}: Vol = 0.390, Ent = %.4f, Dist Req = %.4f\n",
            -0.5 * log(1 - 0.39^2), d_sym2_ff6$req_vol))
cat(sprintf("  Equal-weight portfolio min price gap = %.2f bp (12m block-boot 95%% CI: [%.2f, %.2f] bp)\n",
            ew_gap, ew_ci12[1], ew_ci12[2]))
cat(sprintf("  Optimal rejecting portfolio min price gap = %.2f bp (12m block-boot 95%% CI: [%.2f, %.2f] bp)\n",
            opt_gap, opt_ci12[1], opt_ci12[2]))

# Save FF6 anchor & unified-SDF reversals on KF benchmarks
ff6_anchor <- data.table(
  panel = c("FF6 Two-Point (Equal-Weight)", "FF6 Two-Point (Optimal Port.)"),
  mod_vol = 0.390, mod_ent = -0.5 * log(1 - 0.39^2),
  hj_uncon = hj_ff6, hj_pos = hj_pos_ff6, bcz = bcz_ff6,
  dist_req = d_sym2_ff6$req_vol,
  gap_bp = c(ew_gap, opt_gap),
  gap_ci12_lo = c(ew_ci12[1], opt_ci12[1]),
  gap_ci12_hi = c(ew_ci12[2], opt_ci12[2])
)
fwrite(ff6_anchor, "output/kf_ff6_anchor.csv")

# Also check Monthly Market (N=1) and FF6 (N=6) with the EXACT SAME unified monthly SDFs
Re_mkt_m <- as.matrix(kf_mon[, .(`Mkt-RF`)]) / (1 + kf_mon$RF)
hj_mkt_m <- solve_hj_weighted(Re_mkt_m, p_kf)$hj
hj_pos_mkt_m <- solve_hj_pos_weighted(Re_mkt_m, p_kf)
bcz_mkt_m <- solve_bcz_entropy(as.matrix(kf_mon[, .(`Mkt-RF`)]), 1 + kf_mon$RF)$entropy

kf_rev_rows <- list()
for (nm in c("Time-Add. Stoch. Dis. (g=5)", "Wachter (2013) Table I (g=3)", "Loss Aversion (50%, lam=2.25)", "Barro (g=5, b=35%)")) {
  mod <- models[[nm]]
  m <- mod$m
  vol_m <- sd(m) / mean(m)
  ent_m <- log(mean(m)) - mean(log(m))
  psi <- make_psi_grid(m)

  # Monthly Market
  q_m <- solve_quantile_exact(Re_mkt_m, p_kf, psi, tol = 1e-6)
  g_m <- implied_price_gap_bp(Re_mkt_m[, 1], vol_m, psi)
  ci_m <- block_boot_gap_bp(Re_mkt_m[, 1], vol_m, psi, block_len = 12L, B = 500L)
  kf_rev_rows[[paste0("Mkt_", nm)]] <- data.table(
    dataset = "Monthly Market (N=1)", model = nm,
    mod_vol = vol_m, hj_pos = hj_pos_mkt_m, dist_req = q_m$req_vol,
    ratio = q_m$req_vol / hj_pos_mkt_m, mod_ent = ent_m, bcz = bcz_mkt_m,
    gap_bp = g_m, gap_ci12_lo = ci_m[1], gap_ci12_hi = ci_m[2]
  )

  # Monthly FF6
  q_f <- solve_quantile_exact(Re_ff6, p_kf, psi, tol = 1e-6)
  y_f <- as.numeric(Re_ff6 %*% (q_f$w / sum(abs(q_f$w))))
  g_f <- implied_price_gap_bp(y_f, vol_m, psi)
  ci_f <- block_boot_gap_bp(y_f, vol_m, psi, block_len = 12L, B = 500L)
  kf_rev_rows[[paste0("FF6_", nm)]] <- data.table(
    dataset = "Monthly FF5+Mom (N=6)", model = nm,
    mod_vol = vol_m, hj_pos = hj_pos_ff6, dist_req = q_f$req_vol,
    ratio = q_f$req_vol / hj_pos_ff6, mod_ent = ent_m, bcz = bcz_ff6,
    gap_bp = g_f, gap_ci12_lo = ci_f[1], gap_ci12_hi = ci_f[2]
  )
  if (!is.na(mod$p_dis)) {
    rc_f <- compute_rescue_crash(y_f, m, mod$p_dis)
    peso_rows[[paste0("FF6_", nm)]] <- data.table(
      dataset = "Monthly FF5+Mom", model = nm,
      p_dis_pct = 100 * mod$p_dis,
      m_dis_mean = rc_f$m_dis_mean,
      port_sd_pct = 100 * sd(y_f),
      port_min_pct = 100 * min(y_f),
      rescue_crash_pct = rc_f$r_crash_pct,
      rescue_crash_sd = rc_f$r_crash_sd
    )
  }
}

kf_rev_dt <- rbindlist(kf_rev_rows)
peso_dt   <- rbindlist(peso_rows)
fwrite(kf_rev_dt, "output/kf_unified_reversals.csv")
fwrite(peso_dt,   "output/peso_rescue_crashes.csv")

cat("\n=== PESO-PROBLEM RESCUE CRASHES (UNOBSERVED MONTHLY LOSS NEEDED TO RESCUE MODEL) ===\n")
print(peso_dt[, .(
  Dataset = dataset, Model = model, p_dis = sprintf("%.3f%%", p_dis_pct),
  E_m_dis = round(m_dis_mean, 1), Port_SD = sprintf("%.2f%%", port_sd_pct),
  Worst_Obs = sprintf("%.1f%%", port_min_pct),
  Rescue_Pct = sprintf("%.1f%%", rescue_crash_pct),
  Rescue_SD = sprintf("%.1f SD", rescue_crash_sd)
)])

cat("\n=== UNIFIED KF BENCHMARK CHECKS (IDENTICAL SDF DRAWS TO TABLE 1) ===\n")
print(kf_rev_dt[, .(
  Dataset = dataset, Model = model, ModVol = round(mod_vol, 3),
  HJpos = round(hj_pos, 3), D_Req = round(dist_req, 3),
  ModEnt = round(mod_ent, 4), BCZ = round(bcz, 4),
  Gap_bp = round(gap_bp, 1), CI12 = sprintf("[%.1f, %.1f]", gap_ci12_lo, gap_ci12_hi)
)])

cat("\nDone! All revised outputs saved in output/.\n")
