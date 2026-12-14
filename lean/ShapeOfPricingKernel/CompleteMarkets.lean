import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Data.Finset.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

namespace Nicolai2026
noncomputable section

/-!
# Sharpness of Theorem 1 and the Complete-Market (Strassen) Limit

Formalizes:
1. Monotonicity under payoff expansion: adding extra priced payoffs (such as nonlinear
   option payoffs f(x)) shrinks the set of admissible pricing couplings monotonically.
2. Complete-market uniqueness of the projected SDF: pricing all state indicators 1_{x = j}
   uniquely pins down the conditional expectation m*(j) = E_pi[m | x = j] for every state j
   with positive probability r_j > 0.
3. Complete-market convex-order necessity (Strassen / Jensen direction):
   for every convex function phi : R -> R and every coupling pi with marginals (p, r)
   matching the projected SDF m*(j) = E_pi[m | x = j],
     sum_j r_j * phi(m*(j)) <= sum_i p_i * phi(g_i).
   Hence G must dominate the projected SDF m* = E[m | x] in convex order
   (G is a mean-preserving spread of m*).
4. Strict gap between linear-span Theorem 1 and complete-market Strassen:
   explicit 3-state U-shaped pricing kernel m* = (3/2, 0, 3/2) on x = (-1, 0, 1)
   where the flat candidate G = 1 passes Theorem 1 for (1, x) yet fails once
   a nonlinear payoff (x^2 or a call option) is priced, violating convex order.
-/

/-- Admissible pricing couplings for a given family of priced payoffs `f : Fin K -> Fin n -> R`
    with prices `q : Fin K -> R`. -/
def PricingCouplings {m n K : ℕ} (p : Fin m → ℝ) (r : Fin n → ℝ)
    (g : Fin m → ℝ) (f : Fin K → Fin n → ℝ) (q : Fin K → ℝ) : Set (Fin m → Fin n → ℝ) :=
  {π | (∀ i j, 0 ≤ π i j) ∧ (∀ i, ∑ j, π i j = p i) ∧ (∀ j, ∑ i, π i j = r j) ∧
       (∀ k, ∑ i, ∑ j, π i j * g i * f k j = q k)}

/-- Monotonicity under payoff expansion:
    adding an extra priced payoff `(f_new, q_new)` (for example, an option on `x`)
    can only shrink the set of admissible pricing couplings. -/
theorem payoff_expansion_shrinks_couplings {m n K : ℕ}
    (p : Fin m → ℝ) (r : Fin n → ℝ) (g : Fin m → ℝ)
    (f : Fin K → Fin n → ℝ) (q : Fin K → ℝ)
    (f_new : Fin n → ℝ) (q_new : ℝ) :
    {π ∈ PricingCouplings p r g f q | ∑ i, ∑ j, π i j * g i * f_new j = q_new} ⊆
      PricingCouplings p r g f q :=
  fun _ h => h.1

/-- Complete-market uniqueness of the projected SDF `m*(j) = E_pi[m | x = j]`:
    if every state indicator `1_{x = j}` is priced at `q_state j`, then for every state `j`
    with `r j > 0`, the conditional expectation `(1 / r j) * sum_i pi i j * g i`
    is uniquely pinned down to `q_state j / r j`. -/
theorem projected_sdf_unique {m n : ℕ}
    (r : Fin n → ℝ) (g : Fin m → ℝ) (π : Fin m → Fin n → ℝ) (q_state : Fin n → ℝ)
    (hprice : ∀ j : Fin n, ∑ i : Fin m, π i j * g i = q_state j)
    (j : Fin n) :
    (∑ i : Fin m, (π i j / r j) * g i) = q_state j / r j := by
  have h1 : ∑ i : Fin m, (π i j / r j) * g i = (∑ i : Fin m, π i j * g i) / r j := by
    simp_rw [div_eq_mul_inv]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [h1, hprice j]

/-- Complete-market convex-order necessity (Strassen / Jensen direction):
    Suppose `π` is any coupling with marginals `(p, r)` (`r j > 0`) and state-conditional
    expectation `m_star j = sum_i (π i j / r j) * g i`.
    Then for every convex function `φ : R -> R` on `Set.univ`,
      `sum_j r_j * φ(m_star j) <= sum_i p_i * φ(g_i)`.
    That is, the marginal SDF distribution `G` must dominate the projected SDF `m* = E[m | x]`
    in convex order (`m* <=_cx G`). -/
theorem complete_market_convex_order {m n : ℕ}
    (p : Fin m → ℝ) (r : Fin n → ℝ) (g : Fin m → ℝ) (π : Fin m → Fin n → ℝ)
    (hπ_nonneg : ∀ i j, 0 ≤ π i j)
    (hπ_p : ∀ i, ∑ j, π i j = p i)
    (hπ_r : ∀ j, ∑ i, π i j = r j)
    (hr_pos : ∀ j, 0 < r j)
    (φ : ℝ → ℝ) (hφ : ConvexOn ℝ Set.univ φ) :
    ∑ j : Fin n, r j * φ (∑ i : Fin m, (π i j / r j) * g i) ≤
      ∑ i : Fin m, p i * φ (g i) := by
  have hstate : ∀ j : Fin n,
      r j * φ (∑ i : Fin m, (π i j / r j) * g i) ≤ ∑ i : Fin m, π i j * φ (g i) := by
    intro j
    have hw_nonneg : ∀ i ∈ (Finset.univ : Finset (Fin m)), 0 ≤ π i j / r j :=
      fun i _ => div_nonneg (hπ_nonneg i j) (hr_pos j).le
    have hw_sum : ∑ i ∈ (Finset.univ : Finset (Fin m)), π i j / r j = 1 := by
      simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul, hπ_r j, mul_inv_cancel₀ (hr_pos j).ne']
    have hjensen : φ (∑ i ∈ (Finset.univ : Finset (Fin m)), (π i j / r j) * g i) ≤
        ∑ i ∈ (Finset.univ : Finset (Fin m)), (π i j / r j) * φ (g i) := by
      simpa [smul_eq_mul] using hφ.map_sum_le hw_nonneg hw_sum (fun i _ => Set.mem_univ (g i))
    have hmul := mul_le_mul_of_nonneg_left hjensen (hr_pos j).le
    have hrhs : r j * ∑ i : Fin m, (π i j / r j) * φ (g i) = ∑ i : Fin m, π i j * φ (g i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      field_simp [(hr_pos j).ne']
    linarith
  calc ∑ j : Fin n, r j * φ (∑ i : Fin m, (π i j / r j) * g i)
      ≤ ∑ j : Fin n, ∑ i : Fin m, π i j * φ (g i) := Finset.sum_le_sum fun j _ => hstate j
    _ = ∑ i : Fin m, ∑ j : Fin n, π i j * φ (g i) := Finset.sum_comm
    _ = ∑ i : Fin m, p i * φ (g i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_mul, hπ_p i]

/-- Strict gap between linear-span Theorem 1 and complete-market Strassen:
    On 3 equiprobable states `x = (-1, 0, 1)`, let the true projected SDF be the
    U-shaped kernel `m* = (3/2, 0, 3/2)` (mean `1`, prices `x` at `0` and `x^2` at `1`).
    Consider the flat candidate SDF `g = 1` (constant `1`).
    (1) Linear span passes: `g = 1` prices both `1` and `x` identically to `m*`.
    (2) Nonlinear payoff fails: `g = 1` prices `x^2` at `2/3 != 1 = E[m* x^2]`,
        and fails Strassen's convex-order test `E[(m*)^2] = 3/2 > 1 = E[g^2]`. -/
theorem nonlinear_strictly_tighter_witness :
    let x1 : ℝ := -1
    let x2 : ℝ := 0
    let x3 : ℝ := 1
    let m1 : ℝ := 3 / 2
    let m2 : ℝ := 0
    let m3 : ℝ := 3 / 2
    let g : ℝ := 1
    -- Linear span (1 and x) matched exactly:
    (m1 + m2 + m3) / 3 = (g + g + g) / 3 ∧
    (m1 * x1 + m2 * x2 + m3 * x3) / 3 = (g * x1 + g * x2 + g * x3) / 3 ∧
    -- Nonlinear payoff x^2 mispriced:
    (g * x1^2 + g * x2^2 + g * x3^2) / 3 < (m1 * x1^2 + m2 * x2^2 + m3 * x3^2) / 3 ∧
    -- Strassen convex-order inequality violated for phi(u) = u^2:
    (g^2 + g^2 + g^2) / 3 < (m1^2 + m2^2 + m3^2) / 3 := by
  norm_num

end
end Nicolai2026

#print axioms Nicolai2026.payoff_expansion_shrinks_couplings
#print axioms Nicolai2026.projected_sdf_unique
#print axioms Nicolai2026.complete_market_convex_order
#print axioms Nicolai2026.nonlinear_strictly_tighter_witness
