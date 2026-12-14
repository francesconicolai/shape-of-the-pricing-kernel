import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

namespace Nicolai2026
noncomputable section

/-!
# Section 1-2: Hansen-Jagannathan Bound and Correlation Obstructions

Formalizes:
1. Classic HJ bound from E[m R^e] = 0 and Cauchy-Schwarz equality condition.
2. Countermonotonic lognormal correlation ceiling (Eq. 4) and equal-volatility
   simplification -exp(-sigma^2), strictly greater than -1 for all sigma > 0.
3. Bounded-downside O(sqrt(p)) correlation ceiling for rare-disaster SDFs.
-/

/-- Classic Hansen-Jagannathan identity: from E[m R^e] = 0,
    Cov(m, R^e) = -E[m] * E[R^e], hence SR(R^e) = -Corr(m, R^e) * sigma(m) / E[m]. -/
theorem hj_identity (Em ER sm sR cov : ℝ)
    (hEm : Em ≠ 0) (hsR : sR ≠ 0) (hsm : sm ≠ 0)
    (hprice : cov + Em * ER = 0) :
    ER / sR = -(cov / (sm * sR)) * (sm / Em) := by
  have hcov : cov = -(Em * ER) := by linarith
  rw [hcov]
  field_simp [hEm, hsR, hsm]

/-- Classic Hansen-Jagannathan inequality: if |Corr(m, R^e)| <= 1 and E[m], sigma(m), sigma(R^e) > 0,
    then SR(R^e) <= sigma(m) / E[m]. -/
theorem hj_bound (Em ER sm sR cov : ℝ)
    (hEm : 0 < Em) (hsR : 0 < sR)
    (hprice : cov + Em * ER = 0)
    (hcs : -cov ≤ sm * sR) :
    ER / sR ≤ sm / Em := by
  have hcov : -cov = Em * ER := by linarith
  rw [div_le_div_iff₀ hsR hEm]
  nlinarith

/-- Shape-adjusted HJ inequality: if -Corr(m, R^e) <= rho_max with rho_max > 0,
    then SR(R^e) / rho_max <= sigma(m) / E[m]. -/
theorem shape_adjusted_hj (Em ER sm sR cov rho_max : ℝ)
    (hEm : 0 < Em) (hsm : 0 < sm) (hsR : 0 < sR) (hrho : 0 < rho_max)
    (hprice : cov + Em * ER = 0)
    (hcorr : -cov / (sm * sR) ≤ rho_max) :
    (ER / sR) / rho_max ≤ sm / Em := by
  have hcov : -cov = Em * ER := by linarith
  have h1 : Em * ER ≤ rho_max * (sm * sR) := by
    have hpos : 0 < sm * sR := mul_pos hsm hsR
    have := (div_le_iff₀ hpos).mp hcorr
    linarith
  rw [div_le_iff₀ hrho, div_le_iff₀ hsR]
  have h2 : ER ≤ sm / Em * rho_max * sR := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hEm]
    nlinarith
  exact h2

/-- When rho_max < 1 and SR > 0, the shape-adjusted HJ bound is strictly tighter than classic HJ. -/
theorem shape_strictly_tighter (sr rho_max : ℝ)
    (hsr : 0 < sr) (hrho0 : 0 < rho_max) (hrho1 : rho_max < 1) :
    sr < sr / rho_max := by
  rw [lt_div_iff₀ hrho0]
  nlinarith

/-- Eq. (4): Countermonotonic lognormal correlation formula.
    For m = exp(sm * Z) and R = exp(-sr * Z) with Z ~ N(0, 1):
    E[m] = exp(sm^2/2), E[R] = exp(sr^2/2),
    E[m*R] = exp((sm - sr)^2/2),
    Var(m) = exp(sm^2) * (exp(sm^2) - 1),
    Var(R) = exp(sr^2) * (exp(sr^2) - 1). -/
theorem lognormal_corr_formula (sm sr : ℝ) (hsm : 0 < sm) (hsr : 0 < sr) :
    (Real.exp ((sm - sr)^2 / 2) - Real.exp (sm^2 / 2) * Real.exp (sr^2 / 2)) /
      (Real.sqrt (Real.exp (sm^2) * (Real.exp (sm^2) - 1)) *
       Real.sqrt (Real.exp (sr^2) * (Real.exp (sr^2) - 1))) =
    -(1 - Real.exp (-(sm * sr))) /
      Real.sqrt ((Real.exp (sm^2) - 1) * (Real.exp (sr^2) - 1)) := by
  have h1 : 0 < Real.exp (sm^2) - 1 := by
    have : 1 < Real.exp (sm^2) := Real.one_lt_exp_iff.mpr (sq_pos_of_pos hsm)
    linarith
  have h2 : 0 < Real.exp (sr^2) - 1 := by
    have : 1 < Real.exp (sr^2) := Real.one_lt_exp_iff.mpr (sq_pos_of_pos hsr)
    linarith
  have hnum : Real.exp ((sm - sr)^2 / 2) - Real.exp (sm^2 / 2) * Real.exp (sr^2 / 2) =
      -(Real.exp (sm^2 / 2) * Real.exp (sr^2 / 2) * (1 - Real.exp (-(sm * sr)))) := by
    rw [← Real.exp_add]
    have hexp : sm^2 / 2 + sr^2 / 2 + -(sm * sr) = (sm - sr)^2 / 2 := by ring
    rw [mul_sub, mul_one, ← Real.exp_add, hexp]
    ring
  have hsq1 : Real.sqrt (Real.exp (sm^2) * (Real.exp (sm^2) - 1)) =
      Real.exp (sm^2 / 2) * Real.sqrt (Real.exp (sm^2) - 1) := by
    rw [Real.sqrt_mul (Real.exp_pos _).le]
    have : Real.exp (sm^2) = Real.exp (sm^2 / 2) * Real.exp (sm^2 / 2) := by
      rw [← Real.exp_add]; ring_nf
    rw [this, Real.sqrt_mul_self (Real.exp_pos _).le]
  have hsq2 : Real.sqrt (Real.exp (sr^2) * (Real.exp (sr^2) - 1)) =
      Real.exp (sr^2 / 2) * Real.sqrt (Real.exp (sr^2) - 1) := by
    rw [Real.sqrt_mul (Real.exp_pos _).le]
    have : Real.exp (sr^2) = Real.exp (sr^2 / 2) * Real.exp (sr^2 / 2) := by
      rw [← Real.exp_add]; ring_nf
    rw [this, Real.sqrt_mul_self (Real.exp_pos _).le]
  rw [hnum, hsq1, hsq2, Real.sqrt_mul h1.le]
  have he1 : Real.exp (sm^2 / 2) ≠ 0 := (Real.exp_pos _).ne'
  have he2 : Real.exp (sr^2 / 2) ≠ 0 := (Real.exp_pos _).ne'
  have hs1 : Real.sqrt (Real.exp (sm^2) - 1) ≠ 0 := (Real.sqrt_pos.mpr h1).ne'
  have hs2 : Real.sqrt (Real.exp (sr^2) - 1) ≠ 0 := (Real.sqrt_pos.mpr h2).ne'
  field_simp [he1, he2, hs1, hs2]

/-- Equal-volatility specialization of Eq. (4): when sm = sr = s > 0,
    the countermonotonic lognormal correlation simplifies to -exp(-s^2). -/
theorem lognormal_corr_equal (s : ℝ) (hs : 0 < s) :
    -(1 - Real.exp (-(s * s))) /
      Real.sqrt ((Real.exp (s^2) - 1) * (Real.exp (s^2) - 1)) =
    -Real.exp (-(s^2)) := by
  have hpos : 0 < Real.exp (s^2) - 1 := by
    have : 1 < Real.exp (s^2) := Real.one_lt_exp_iff.mpr (sq_pos_of_pos hs)
    linarith
  rw [Real.sqrt_mul_self hpos.le]
  have hne : Real.exp (s^2) - 1 ≠ 0 := hpos.ne'
  rw [div_eq_iff hne]
  have hmul : Real.exp (-(s^2)) * Real.exp (s^2) = 1 := by
    rw [← Real.exp_add]; simp
  have hss : s * s = s^2 := by ring
  rw [hss]
  linarith [mul_sub (Real.exp (-(s^2))) (Real.exp (s^2)) 1]

/-- Strict obstruction for lognormals: for all sm, sr > 0,
    the countermonotonic lognormal correlation is strictly greater than -1. -/
theorem lognormal_corr_gt_neg_one (sm sr : ℝ) (hsm : 0 < sm) (hsr : 0 < sr) :
    -1 < -(1 - Real.exp (-(sm * sr))) /
      Real.sqrt ((Real.exp (sm^2) - 1) * (Real.exp (sr^2) - 1)) := by
  have h1 : 0 < Real.exp (sm^2) - 1 := by
    have : 1 < Real.exp (sm^2) := Real.one_lt_exp_iff.mpr (sq_pos_of_pos hsm)
    linarith
  have h2 : 0 < Real.exp (sr^2) - 1 := by
    have : 1 < Real.exp (sr^2) := Real.one_lt_exp_iff.mpr (sq_pos_of_pos hsr)
    linarith
  have hden : 0 < Real.sqrt ((Real.exp (sm^2) - 1) * (Real.exp (sr^2) - 1)) :=
    Real.sqrt_pos.mpr (mul_pos h1 h2)
  rw [lt_div_iff₀ hden]
  have hnum_pos : 0 < 1 - Real.exp (-(sm * sr)) := by
    have : Real.exp (-(sm * sr)) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    linarith
  suffices hsq : (1 - Real.exp (-(sm * sr)))^2 < (Real.exp (sm^2) - 1) * (Real.exp (sr^2) - 1) by
    have hlt : 1 - Real.exp (-(sm * sr)) <
        Real.sqrt ((Real.exp (sm^2) - 1) * (Real.exp (sr^2) - 1)) := by
      rw [← Real.sqrt_sq hnum_pos.le]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq
    linarith
  have h_upper : 1 - Real.exp (-(sm * sr)) < sm * sr := by
    have hne : -(sm * sr) ≠ 0 := by nlinarith
    have := Real.add_one_lt_exp hne
    linarith
  have hm_lt : sm^2 < Real.exp (sm^2) - 1 := by
    have hne : sm^2 ≠ 0 := (sq_pos_of_pos hsm).ne'
    have := Real.add_one_lt_exp hne
    linarith
  have hr_lt : sr^2 < Real.exp (sr^2) - 1 := by
    have hne : sr^2 ≠ 0 := (sq_pos_of_pos hsr).ne'
    have := Real.add_one_lt_exp hne
    linarith
  have h1sq : (1 - Real.exp (-(sm * sr)))^2 < (sm * sr)^2 := by nlinarith
  have h2sq : (sm * sr)^2 < (Real.exp (sm^2) - 1) * (Real.exp (sr^2) - 1) := by
    have : (sm * sr)^2 = sm^2 * sr^2 := by ring
    rw [this]
    exact mul_lt_mul'' hm_lt hr_lt (sq_nonneg sm) (sq_nonneg sr)
  linarith

/-- Bounded-downside O(sqrt(p)) correlation ceiling (Section 2):
    If a two-state SDF has disaster probability p in (0, 1) and a return R^e is
    bounded below by -L (so conditional mean in the disaster state is >= -L),
    then -Corr(m, R^e) <= ((mu + L) / sigma) * sqrt(p / (1 - p)). -/
theorem bounded_downside_corr_ceiling (p mu sigma L cond_dis : ℝ)
    (hp0 : 0 < p) (hp1 : p < 1) (hsigma : 0 < sigma)
    (hlower : -L ≤ cond_dis) :
    (p * (mu - cond_dis)) / (Real.sqrt (p * (1 - p)) * sigma) ≤
    ((mu + L) / sigma) * Real.sqrt (p / (1 - p)) := by
  have h1p : 0 < 1 - p := by linarith
  have hnum : mu - cond_dis ≤ mu + L := by linarith
  have hsq : p / Real.sqrt (p * (1 - p)) = Real.sqrt (p / (1 - p)) := by
    rw [Real.sqrt_mul hp0.le, Real.sqrt_div hp0.le]
    have hsp : Real.sqrt p ≠ 0 := (Real.sqrt_pos.mpr hp0).ne'
    have hs1p : Real.sqrt (1 - p) ≠ 0 := (Real.sqrt_pos.mpr h1p).ne'
    have hp_sq : Real.sqrt p * Real.sqrt p = p := Real.mul_self_sqrt hp0.le
    field_simp [hsp, hs1p]
    linarith
  have hrew : (p * (mu - cond_dis)) / (Real.sqrt (p * (1 - p)) * sigma) =
      ((mu - cond_dis) / sigma) * (p / Real.sqrt (p * (1 - p))) := by
    have hden1 : Real.sqrt (p * (1 - p)) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hp0 h1p)).ne'
    field_simp [hden1, hsigma.ne']
  rw [hrew, hsq]
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  exact div_le_div_of_nonneg_right hnum hsigma.le

end
end Nicolai2026

#print axioms Nicolai2026.hj_identity
#print axioms Nicolai2026.hj_bound
#print axioms Nicolai2026.shape_adjusted_hj
#print axioms Nicolai2026.shape_strictly_tighter
#print axioms Nicolai2026.lognormal_corr_formula
#print axioms Nicolai2026.lognormal_corr_equal
#print axioms Nicolai2026.lognormal_corr_gt_neg_one
#print axioms Nicolai2026.bounded_downside_corr_ceiling
