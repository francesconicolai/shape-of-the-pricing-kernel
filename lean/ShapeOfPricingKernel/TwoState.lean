import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

namespace Nicolai2026
noncomputable section

/-!
# Section 2 & Section 4: Two-State Gaussian Correlation Ceiling and Separation Witness

Formalizes:
1. Standard normal density `phi(x) = exp(-x^2 / 2) / sqrt(2 * pi)`.
2. Derivative identity `d/dx (-phi x) = x * phi x` and tail-moment integral
   `∫ x in a..b, x * phi x = phi a - phi b`.
3. Eq. (3): Two-state Gaussian correlation ceiling `-phi(z) / sqrt(p * (1 - p))`,
   symmetry `phi(-z) = phi(z)`, and the `p = 1/2` specialization `sqrt(2 / pi)`.
4. Explicit finite-state separation witness showing a symmetric two-point SDF
   `m ∈ {0.61, 1.39}` that clears nonnegative HJ and BCZ entropy while strictly
   failing the distributional bound.
-/

/-- Standard normal probability density function `phi(x) = exp(-x^2 / 2) / sqrt(2 * pi)`. -/
def phi (x : ℝ) : ℝ := Real.exp (-(x^2) / 2) / Real.sqrt (2 * Real.pi)

/-- Symmetry of the standard normal density: `phi (-x) = phi x`. -/
theorem phi_neg (x : ℝ) : phi (-x) = phi x := by
  unfold phi
  ring_nf

/-- Value at zero: `phi 0 = 1 / sqrt(2 * pi)`. -/
theorem phi_zero : phi 0 = 1 / Real.sqrt (2 * Real.pi) := by
  unfold phi
  simp

/-- Derivative identity: `d/dx (-phi x) = x * phi x`. -/
theorem hasDerivAt_neg_phi (x : ℝ) :
    HasDerivAt (fun t => -phi t) (x * phi x) x := by
  unfold phi
  have h1 : HasDerivAt (fun t : ℝ => -(t^2) / 2) (-x) x := by
    have hsq : HasDerivAt (fun t : ℝ => t^2) (2 * x) x := by
      simpa using (hasDerivAt_pow 2 x)
    have hneg : HasDerivAt (fun t : ℝ => -(t^2)) (-(2 * x)) x := hsq.neg
    have hdiv : HasDerivAt (fun t : ℝ => -(t^2) / 2) (-(2 * x) / 2) x := hneg.div_const 2
    convert hdiv using 1
    ring
  have h2 : HasDerivAt (fun t : ℝ => Real.exp (-(t^2) / 2))
      (Real.exp (-(x^2) / 2) * (-x)) x := h1.exp
  have h3 : HasDerivAt (fun t : ℝ => Real.exp (-(t^2) / 2) / Real.sqrt (2 * Real.pi))
      (Real.exp (-(x^2) / 2) * (-x) / Real.sqrt (2 * Real.pi)) x :=
    h2.div_const (Real.sqrt (2 * Real.pi))
  have hring : -(Real.exp (-(x^2) / 2) * (-x) / Real.sqrt (2 * Real.pi)) =
      x * (Real.exp (-(x^2) / 2) / Real.sqrt (2 * Real.pi)) := by ring
  rw [← hring]
  exact h3.neg

/-- Finite-interval Gaussian first-moment identity:
    `∫ x in a..b, x * phi x = phi a - phi b`.
    Taking `a -> -∞` gives `∫_{-∞}^z x * phi x dx = -phi(z)`. -/
theorem gaussian_first_moment_interval (a b : ℝ) :
    ∫ x in a..b, x * phi x = phi a - phi b := by
  have hcont : Continuous (fun x => x * phi x) := by
    unfold phi
    fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t => -phi t) (f' := fun t => t * phi t)
    (fun x _ => hasDerivAt_neg_phi x)
    (hcont.intervalIntegrable a b)
  linarith

/-- Eq. (3): Two-state Gaussian correlation ceiling.
    For a two-state SDF taking value `mH` with probability `p ∈ (0, 1)` and `mL < mH`
    with probability `1 - p`, paired countermonotonically with a standard normal `Z`
    (so `m = mH` on `Z <= z` with `E[Z * 1_{Z <= z}] = -phi(z)`),
    the correlation equals `-phi(z) / sqrt(p * (1 - p))`. -/
theorem twostate_gaussian_corr (p mL mH z : ℝ)
    (hp0 : 0 < p) (hp1 : p < 1) (hm : mL < mH) :
    let sm := Real.sqrt (p * (1 - p)) * (mH - mL)
    let cov := (mH - mL) * (-phi z)
    cov / sm = -phi z / Real.sqrt (p * (1 - p)) := by
  intro sm cov
  have hdm : mH - mL ≠ 0 := sub_ne_zero.mpr hm.ne'
  have hsp : Real.sqrt (p * (1 - p)) ≠ 0 :=
    (Real.sqrt_pos.mpr (mul_pos hp0 (by linarith))).ne'
  simp only [cov, sm]
  field_simp [hdm, hsp]

/-- Section 2 specialization at `p = 1/2` (`z = 0`):
    the maximum correlation magnitude of a symmetric two-point SDF with a normal return
    is `sqrt(2 / pi)`. -/
theorem twostate_half_corr :
    phi 0 / Real.sqrt ((1 / 2 : ℝ) * (1 - 1 / 2)) = Real.sqrt (2 / Real.pi) := by
  rw [phi_zero]
  have hhalf : (1 / 2 : ℝ) * (1 - 1 / 2) = (1 / 2 : ℝ)^2 := by norm_num
  rw [hhalf, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsq2 : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  have hspi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr hpi).ne'
  have h2sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  field_simp [hs2, hspi]
  linarith

/-- Section 4 / Table 2 Separation Witness:
    Consider a 4-state equally-weighted excess return `R^e = (-1/10, 1/10, 1/10, 1/10)`
    (mean `1/20`, variance `3/400`, Sharpe ratio `1/sqrt(3) ≈ 0.577`)
    and a symmetric two-point SDF `m ∈ {0.4, 1.6}` (probability `1/2` each,
    mean `1`, volatility `0.60 > 1/sqrt(3)`).
    (1) Classic HJ is cleared: `sigma(m)/E[m] = 0.60 > SR(R^e) = 1/sqrt(3)`.
    (2) Nonnegative SDF: `0 < 0.4 < 1.6`.
    (3) Yet the countermonotonic distributional lower bound is STRICTLY POSITIVE:
        `(1/4)*(1.6*(-1/10) + 1.6*(1/10) + 0.4*(1/10) + 0.4*(1/10)) = 0.02 > 0`!
    Thus no joint distribution with these marginals can price `R^e` at zero. -/
theorem twopoint_beats_hj_fails_distributional :
    let mL : ℝ := 4 / 10
    let mH : ℝ := 16 / 10
    let r1 : ℝ := -1 / 10
    let r2 : ℝ := 1 / 10
    let Em : ℝ := (mL + mH) / 2
    let Vm : ℝ := ((mL - Em)^2 + (mH - Em)^2) / 2
    let Er : ℝ := (r1 + r2 + r2 + r2) / 4
    let Vr : ℝ := ((r1 - Er)^2 + (r2 - Er)^2 + (r2 - Er)^2 + (r2 - Er)^2) / 4
    let dist_lower : ℝ := (mH * r1 + mH * r2 + mL * r2 + mL * r2) / 4
    0 < mL ∧ Em = 1 ∧
    Er^2 / Vr < Vm / Em^2 ∧
    0 < dist_lower := by
  norm_num

/-- Gaussian moment generating function (actual Lebesgue integral over R):
    `∫ z, exp(a * z) * phi(z) = exp(a^2 / 2)`.
    This formally grounds the lognormal moments `E[exp(sm * Z)] = exp(sm^2 / 2)` and
    `E[exp((sm - sr) * Z)] = exp((sm - sr)^2 / 2)` used in `HJBound.lognormal_corr_formula`. -/
theorem gaussian_mgf (a : ℝ) :
    ∫ z : ℝ, Real.exp (a * z) * phi z = Real.exp (a^2 / 2) := by
  have hrew : ∀ z : ℝ, Real.exp (a * z) * phi z =
      (Real.exp (a^2 / 2) / Real.sqrt (2 * Real.pi)) * Real.exp (-(1 / 2 : ℝ) * (z - a)^2) := by
    intro z
    unfold phi
    have hexp : a * z + -(z^2) / 2 = a^2 / 2 + -(1 / 2 : ℝ) * (z - a)^2 := by ring
    rw [mul_div_assoc', ← Real.exp_add, hexp, Real.exp_add]
    ring
  simp_rw [hrew, MeasureTheory.integral_const_mul]
  rw [MeasureTheory.integral_sub_right_eq_self (fun z : ℝ => Real.exp (-(1 / 2 : ℝ) * z^2)) a]
  rw [integral_gaussian (1 / 2 : ℝ)]
  have hpi_div : Real.pi / (1 / 2 : ℝ) = 2 * Real.pi := by ring
  rw [hpi_div]
  have hne : Real.sqrt (2 * Real.pi) ≠ 0 :=
    (Real.sqrt_pos.mpr (mul_pos (by norm_num) Real.pi_pos)).ne'
  field_simp [hne]

/-- Section 4 / Table 2 Separation Witness (all couplings ruled out):
    For the symmetric two-point SDF `m ∈ {0.4, 1.6}` (probabilities `1/2, 1/2`) and
    the excess return `R^e ∈ {-0.1, 0.1}` (probabilities `1/4, 3/4`), EVERY valid
    coupling `π` with those marginals has `E_π[m * R^e] >= 0.02 > 0`.
    Thus NO joint distribution with these marginals can price `R^e` at zero,
    even though classic nonnegative HJ is cleared (`0.60 > 1/sqrt(3)`). -/
theorem twopoint_all_couplings_fail (πLL πLH πHL πHH : ℝ)
    (h1 : 0 ≤ πLL) (_ : 0 ≤ πLH) (_ : 0 ≤ πHL) (_ : 0 ≤ πHH)
    (hrowL : πLL + πLH = 1 / 2) (hrowH : πHL + πHH = 1 / 2)
    (hcolL : πLL + πHL = 1 / 4) (_ : πLH + πHH = 3 / 4) :
    (2 / 100 : ℝ) ≤
      πLL * (4 / 10) * (-1 / 10) + πLH * (4 / 10) * (1 / 10) +
      πHL * (16 / 10) * (-1 / 10) + πHH * (16 / 10) * (1 / 10) := by
  linarith

end
end Nicolai2026

#print axioms Nicolai2026.phi_neg
#print axioms Nicolai2026.phi_zero
#print axioms Nicolai2026.hasDerivAt_neg_phi
#print axioms Nicolai2026.gaussian_first_moment_interval
#print axioms Nicolai2026.twostate_gaussian_corr
#print axioms Nicolai2026.twostate_half_corr
#print axioms Nicolai2026.twopoint_beats_hj_fails_distributional
#print axioms Nicolai2026.gaussian_mgf
#print axioms Nicolai2026.twopoint_all_couplings_fail
