import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

namespace Nicolai2026
noncomputable section

/-!
# Sections 4-5: BCZ Entropy, Rescue Crash Formula, Admissible Convexity,
  Unbounded Skewness Caveat, and Upper Superquantile

Formalizes:
1. BCZ relative entropy bound L(m) >= E[log R] - log R_f (Eq. 9) on finite states.
2. Exact peso rescue crash formula r_crash* (Eq. 10) and its monotonicity.
3. Convexity of the admissible quantile set G_adm.
4. Unbounded skewness under independent mean-one multiplicative noise (Section 5.3):
   preserves every asset price while sending skewness to +infinity at fixed small variance.
5. Upper superquantile ES^+_p vs naive conditional expectation collapse under atoms.
-/

/-- Finite-state BCZ relative entropy bound (Eq. 9):
    For positive probabilities p_i (sum = 1), positive SDF m_i, positive gross return R_i
    with sum p_i m_i R_i = 1, and R_f = 1 / (sum p_i m_i):
    log(sum p_i m_i) - sum p_i log(m_i) >= sum p_i log(R_i) - log(R_f). -/
theorem bcz_entropy_bound {ι : Type*} (s : Finset ι) (p m R : ι → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hsum : ∑ i ∈ s, p i = 1)
    (hm : ∀ i ∈ s, 0 < m i) (hR : ∀ i ∈ s, 0 < R i)
    (hprice : ∑ i ∈ s, p i * (m i * R i) = 1) :
    let Em := ∑ i ∈ s, p i * m i
    let Rf := 1 / Em
    (∑ i ∈ s, p i * Real.log (R i)) - Real.log Rf ≤
      Real.log Em - ∑ i ∈ s, p i * Real.log (m i) := by
  intro Em Rf
  have hEm_pos : 0 < Em := by
    have h1 : ∃ i ∈ s, 0 < p i := by
      by_contra h
      push Not at h
      have h0 : ∑ i ∈ s, p i = 0 :=
        Finset.sum_eq_zero (fun i hi => le_antisymm (h i hi) (hp i hi))
      linarith
    rcases h1 with ⟨i₀, hi₀, hpi₀⟩
    exact Finset.sum_pos' (fun i hi => mul_nonneg (hp i hi) (hm i hi).le)
      ⟨i₀, hi₀, mul_pos hpi₀ (hm i₀ hi₀)⟩
  -- Use log(u) <= u - 1 for u > 0 (Gibbs / Jensen inequality)
  have hjensen : ∑ i ∈ s, p i * Real.log (m i * R i) ≤ 0 := by
    have hle : ∑ i ∈ s, p i * Real.log (m i * R i) ≤
        ∑ i ∈ s, p i * (m i * R i - 1) := by
      refine Finset.sum_le_sum fun i hi =>
        mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (mul_pos (hm i hi) (hR i hi))) (hp i hi)
    have hsub : ∑ i ∈ s, p i * (m i * R i - 1) =
        (∑ i ∈ s, p i * (m i * R i)) - ∑ i ∈ s, p i := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    linarith
  have hsplit : ∑ i ∈ s, p i * Real.log (m i * R i) =
      (∑ i ∈ s, p i * Real.log (m i)) + (∑ i ∈ s, p i * Real.log (R i)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [Real.log_mul (hm i hi).ne' (hR i hi).ne', mul_add]
  have hRf : Real.log Rf = -Real.log Em := by
    simp only [Rf, one_div, Real.log_inv]
  rw [hRf]
  linarith

/-- Eq. (10): Exact peso rescue crash formula.
    If the countermonotonic pricing integral on the observed (1 - p_dis) sample is obs_int
    and the top-p_dis SDF mass is D > 0, then r_crash* = -((1 - p_dis) * obs_int) / D
    is the unique crash return that sets total countermonotonic pricing error to zero. -/
theorem rescue_crash_exact (p_dis obs_int D r_crash : ℝ) (hD : D ≠ 0) :
    (1 - p_dis) * obs_int + D * r_crash = 0 ↔
      r_crash = -((1 - p_dis) * obs_int) / D := by
  constructor
  · intro h
    rw [eq_div_iff hD]
    linarith
  · intro h
    rw [h]
    field_simp [hD]
    ring

/-- If the observed sample yields a positive pricing violation obs_int > 0 with p_dis < 1 and D > 0,
    then the rescue crash is strictly negative. -/
theorem rescue_crash_neg (p_dis obs_int D : ℝ)
    (hp1 : p_dis < 1) (hobs : 0 < obs_int) (hD : 0 < D) :
    -((1 - p_dis) * obs_int) / D < 0 := by
  have h1 : 0 < (1 - p_dis) * obs_int := mul_pos (by linarith) hobs
  exact div_neg_of_neg_of_pos (by linarith) hD

/-- Convexity of the admissible quantile set G_adm (Section 5.3):
    If two quantile curves G1, G2 satisfy the distributional bound for all w,
    then any convex combination t * G1 + (1 - t) * G2 (0 <= t <= 1) also satisfies it. -/
theorem admissible_set_convex {W : Type*} {n : ℕ}
    (G1 G2 : Fin n → ℝ) (F : W → Fin n → ℝ) (q : W → ℝ)
    (h1 : ∀ w, ∑ i : Fin n, G1 i * F w i ≤ q w)
    (h2 : ∀ w, ∑ i : Fin n, G2 i * F w i ≤ q w)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∀ w, ∑ i : Fin n, (t * G1 i + (1 - t) * G2 i) * F w i ≤ q w := by
  intro w
  have hlin : ∑ i : Fin n, (t * G1 i + (1 - t) * G2 i) * F w i =
      t * (∑ i : Fin n, G1 i * F w i) + (1 - t) * (∑ i : Fin n, G2 i * F w i) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    ring
  rw [hlin]
  nlinarith [h1 w, h2 w]

/-- Section 5.3 Unbounded Skewness Caveat:
    Consider a two-point positive mean-one multiplicative noise epsilon taking
    value (1 - a) with probability (1 - p) and (1 + a*(1-p)/p) with probability p.
    Fix a = sqrt(delta * p / (1 - p)) with delta > 0 and p < 1 / (1 + delta).
    Then:
    (1) epsilon > 0 everywhere,
    (2) E[epsilon] = 1 (so multiplying an independent SDF m_0 preserves E[(m_0*eps)*x] = E[m_0*x]),
    (3) Var(epsilon) = delta (fixed small variance),
    (4) Skewness(epsilon) = (1 - 2*p) / sqrt(p * (1 - p)), which diverges as p -> 0. -/
theorem multiplicative_noise_moments (p delta : ℝ)
    (hp0 : 0 < p) (hp1 : p < 1) (hdelta : 0 < delta)
    (hpos_cond : delta * p < 1 - p) :
    let a := Real.sqrt (delta * p / (1 - p))
    let eL := 1 - a
    let eH := 1 + a * (1 - p) / p
    0 < eL ∧ 0 < eH ∧
    (1 - p) * eL + p * eH = 1 ∧
    (1 - p) * (eL - 1)^2 + p * (eH - 1)^2 = delta ∧
    ((1 - p) * (eL - 1)^3 + p * (eH - 1)^3) / (Real.sqrt delta)^3 =
      (1 - 2 * p) / Real.sqrt (p * (1 - p)) := by
  intro a eL eH
  have h1p : 0 < 1 - p := by linarith
  have ha_sq : a^2 = delta * p / (1 - p) :=
    Real.sq_sqrt (div_nonneg (mul_nonneg hdelta.le hp0.le) h1p.le)
  have ha_pos : 0 < a := Real.sqrt_pos.mpr (div_pos (mul_pos hdelta hp0) h1p)
  have ha_lt1 : a < 1 := by
    have hlt : delta * p / (1 - p) < 1 := (div_lt_one h1p).mpr hpos_cond
    calc a = Real.sqrt (delta * p / (1 - p)) := rfl
      _ < Real.sqrt 1 := Real.sqrt_lt_sqrt (div_nonneg (mul_nonneg hdelta.le hp0.le) h1p.le) hlt
      _ = 1 := Real.sqrt_one
  refine ⟨by linarith, by positivity, ?_, ?_, ?_⟩
  · simp only [eL, eH]
    field_simp [hp0.ne']
    ring
  · simp only [eL, eH]
    have hsub1 : 1 - a - 1 = -a := by ring
    have hsub2 : 1 + a * (1 - p) / p - 1 = a * (1 - p) / p := by ring
    rw [hsub1, hsub2]
    have hsimp : (1 - p) * (-a)^2 + p * (a * (1 - p) / p)^2 = a^2 * (1 - p) / p := by
      field_simp [hp0.ne']; ring
    rw [hsimp, ha_sq]
    field_simp [hp0.ne', h1p.ne']
  · simp only [eL, eH]
    have hsub1 : 1 - a - 1 = -a := by ring
    have hsub2 : 1 + a * (1 - p) / p - 1 = a * (1 - p) / p := by ring
    rw [hsub1, hsub2]
    have hnum : (1 - p) * (-a)^3 + p * (a * (1 - p) / p)^3 =
        a^3 * (1 - p) * (1 - 2 * p) / p^2 := by
      field_simp [hp0.ne']; ring
    rw [hnum]
    have ha_eq : a = Real.sqrt delta * Real.sqrt p / Real.sqrt (1 - p) := by
      simp only [a]
      rw [Real.sqrt_div (mul_nonneg hdelta.le hp0.le), Real.sqrt_mul hdelta.le]
    have hsd : Real.sqrt delta ≠ 0 := (Real.sqrt_pos.mpr hdelta).ne'
    have hsp : Real.sqrt p ≠ 0 := (Real.sqrt_pos.mpr hp0).ne'
    have hs1p : Real.sqrt (1 - p) ≠ 0 := (Real.sqrt_pos.mpr h1p).ne'
    rw [ha_eq, Real.sqrt_mul hp0.le]
    have hp_sq : Real.sqrt p ^ 2 = p := Real.sq_sqrt hp0.le
    have h1p_sq : Real.sqrt (1 - p) ^ 2 = 1 - p := Real.sq_sqrt h1p.le
    field_simp [hsd, hsp, hs1p, hp0.ne']
    calc (Real.sqrt p) ^ 4 * (1 - p) * (1 - p * 2)
        = (Real.sqrt p ^ 2) ^ 2 * (1 - p) * (1 - p * 2) := by ring
      _ = p ^ 2 * (Real.sqrt (1 - p) ^ 2) * (1 - p * 2) := by rw [hp_sq, h1p_sq]

/-- Section 5.3: Upper superquantile vs naive conditional expectation with an atom at the minimum.
    Consider a two-point mean-one SDF placing mass (1 - q) at m_L < 1 and mass q at m_H > 1
    with (1 - q) * m_L + q * m_H = 1.
    If p > q (so 1 - p < 1 - q, meaning the (1 - p)-quantile equals m_L):
    (1) The naive event {m >= Q(1 - p)} = {m >= m_L} has probability 1, so the naive
        conditional expectation collapses to E[m] = 1.
    (2) The upper superquantile ES^+_p(m) = (q * m_H + (p - q) * m_L) / p is strictly > 1! -/
theorem superquantile_vs_naive_atom (p q mL mH : ℝ)
    (hq0 : 0 < q) (hqlt : q < p) (hp1 : p < 1)
    (hmL : mL < 1) (hmean : (1 - q) * mL + q * mH = 1) :
    1 < (q * mH + (p - q) * mL) / p := by
  have hp0 : 0 < p := lt_trans hq0 hqlt
  rw [one_lt_div hp0]
  have hqmH : q * mH = 1 - (1 - q) * mL := by linarith
  rw [hqmH]
  nlinarith

/-- Unbounded skewness as `p -> 0+`: for any threshold `M`, there exists `p ∈ (0, 1)`
    with `(1 - 2 * p) / sqrt(p * (1 - p)) > M`. -/
theorem skewness_unbounded (M : ℝ) :
    ∃ p : ℝ, 0 < p ∧ p < 1 ∧ M < (1 - 2 * p) / Real.sqrt (p * (1 - p)) := by
  let K : ℝ := max M 0 + 1
  have hK : 0 < K := by positivity
  let p : ℝ := 1 / (4 * K^2 + 4)
  have hp0 : 0 < p := by positivity
  have hp_le : p ≤ 1 / 4 := by
    simp only [p]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hp1 : p < 1 := by linarith
  have h1p : 0 < 1 - p := by linarith
  have hnum : (1 / 2 : ℝ) ≤ 1 - 2 * p := by linarith
  have hden_sq : p * (1 - p) < 1 / (4 * K^2) := by
    have hlt1 : p < 1 / (4 * K^2) := by
      simp only [p]
      exact div_lt_div_of_pos_left one_pos (by positivity) (by linarith)
    nlinarith
  have hden : Real.sqrt (p * (1 - p)) < 1 / (2 * K) := by
    have hsq : Real.sqrt (1 / (4 * K^2)) = 1 / (2 * K) := by
      have : (1 / (4 * K^2)) = (1 / (2 * K))^2 := by field_simp [hK.ne']; ring
      rw [this, Real.sqrt_sq (by positivity)]
    rw [← hsq]
    exact Real.sqrt_lt_sqrt (mul_nonneg hp0.le h1p.le) hden_sq
  have hden_pos : 0 < Real.sqrt (p * (1 - p)) := Real.sqrt_pos.mpr (mul_pos hp0 h1p)
  refine ⟨p, hp0, hp1, ?_⟩
  have hgt : K < (1 - 2 * p) / Real.sqrt (p * (1 - p)) := by
    rw [lt_div_iff₀ hden_pos]
    have hmul : K * Real.sqrt (p * (1 - p)) < K * (1 / (2 * K)) :=
      mul_lt_mul_of_pos_left hden hK
    have hsimp : K * (1 / (2 * K)) = 1 / 2 := by field_simp [hK.ne']
    linarith
  have hMK : M < K := lt_of_le_of_lt (le_max_left M 0) (lt_add_one _)
  linarith

/-- Independence-based price preservation (Section 5.3):
    Multiplying any SDF `m₀` by an independent mean-one variable `ε` (`∑ k, w k * ε k = 1`)
    preserves every asset price `E[(m₀ * ε) * x] = E[m₀ * x]`. -/
theorem independent_noise_preserves_prices {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (p m₀ x : ι → ℝ) (w ε : κ → ℝ) (hmean : ∑ k ∈ t, w k * ε k = 1) :
    ∑ i ∈ s, ∑ k ∈ t, (p i * w k) * (m₀ i * ε k) * x i =
      ∑ i ∈ s, p i * m₀ i * x i := by
  refine Finset.sum_congr rfl fun i _ => ?_
  have hfac : ∑ k ∈ t, (p i * w k) * (m₀ i * ε k) * x i =
      (p i * m₀ i * x i) * ∑ k ∈ t, w k * ε k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hfac, hmean, mul_one]

end
end Nicolai2026

#print axioms Nicolai2026.bcz_entropy_bound
#print axioms Nicolai2026.rescue_crash_exact
#print axioms Nicolai2026.rescue_crash_neg
#print axioms Nicolai2026.admissible_set_convex
#print axioms Nicolai2026.multiplicative_noise_moments
#print axioms Nicolai2026.superquantile_vs_naive_atom
#print axioms Nicolai2026.skewness_unbounded
#print axioms Nicolai2026.independent_noise_preserves_prices
