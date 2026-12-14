import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Compactness.Compact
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
3. Full finite-state Strassen theorem (`strassen_finite_iff`):
   There exists a martingale coupling `pi` with marginals `(p, r)` and conditional
   expectation `E_pi[m | x = j] = m*(j)` IF AND ONLY IF `G` dominates `m*` in convex order:
     `sum_j r_j * phi(m*(j)) <= sum_i p_i * phi(g_i)` for every convex `phi : R -> R`.
   - Necessity proved via Jensen's inequality (`complete_market_convex_order`).
   - Sufficiency proved via compactness and convexity of the row-simplex image,
     Hahn-Banach separation (`geometric_hahn_banach_point_closed`), and a convex
     piecewise-affine test function `phi(u) = max_j (-beta_j - gamma_j * u)`.
4. Strict gap between linear-span Theorem 1 and complete-market Strassen:
   explicit 3-state U-shaped pricing kernel m* = (3/2, 0, 3/2) on x = (-1, 0, 1)
   where the flat candidate G = 1 passes Theorem 1 for (1, x) yet fails once
   a nonlinear payoff (x^2) is priced, violating convex order.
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
    if every state indicator `1_{x = j}` is priced at `q_state j`, then for every state `j`,
    the conditional expectation `(1 / r j) * sum_i pi i j * g i` equals `q_state j / r j`. -/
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
      `sum_j r_j * φ(m_star j) <= sum_i p_i * φ(g_i)`. -/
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

/-- Full finite-state Strassen theorem (both necessity and sufficiency):
    On finite spaces `Fin m` (SDF support `g` with probabilities `p`) and `Fin (n + 1)`
    (asset states with positive probabilities `r` and projected SDF `m_star`),
    there exists a martingale coupling `π` with marginals `(p, r)` and conditional
    expectation `E_π[m | x = j] = m_star j` IF AND ONLY IF `G` dominates `m_star`
    in convex order (`sum_j r_j * φ(m_star j) <= sum_i p_i * φ(g_i)` for every convex `φ`). -/
theorem strassen_finite_iff {m n : ℕ}
    (p : Fin m → ℝ) (r : Fin (n + 1) → ℝ)
    (g : Fin m → ℝ) (m_star : Fin (n + 1) → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (hr_pos : ∀ j, 0 < r j) :
    (∃ π : Fin m → Fin (n + 1) → ℝ,
      (∀ i j, 0 ≤ π i j) ∧ (∀ i, ∑ j, π i j = p i) ∧
      (∀ j, ∑ i, π i j = r j) ∧ (∀ j, ∑ i, π i j * g i = r j * m_star j)) ↔
    (∀ φ : ℝ → ℝ, ConvexOn ℝ Set.univ φ →
      ∑ j : Fin (n + 1), r j * φ (m_star j) ≤ ∑ i : Fin m, p i * φ (g i)) := by
  constructor
  · rintro ⟨π, hnn, hpp, hrr, hcond⟩ φ hφ
    have hbase := complete_market_convex_order p r g π hnn hpp hrr hr_pos φ hφ
    have hms : ∀ j : Fin (n + 1), (∑ i : Fin m, (π i j / r j) * g i) = m_star j := by
      intro j
      have h1 : ∑ i : Fin m, (π i j / r j) * g i = (∑ i : Fin m, π i j * g i) / r j := by
        simp_rw [div_eq_mul_inv]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [h1, hcond j, mul_div_cancel_left₀ _ (hr_pos j).ne']
    simpa only [hms] using hbase
  · intro hcx
    -- Define the row-simplex polytope of nonnegative matrices with row sums `p`
    let RowSimplex : Set (Fin m → Fin (n + 1) → ℝ) :=
      {π | (∀ i j, 0 ≤ π i j) ∧ (∀ i, ∑ j, π i j = p i)}
    let T : (Fin m → Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) :=
      fun π => (fun j => ∑ i, π i j, fun j => ∑ i, π i j * g i)
    let S : Set ((Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)) := T '' RowSimplex
    let target : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) := (r, fun j => r j * m_star j)
    by_contra hno
    have hnot_mem : target ∉ S := by
      rintro ⟨π, ⟨hnn, hpp⟩, hTeq⟩
      have h1 : (fun j => ∑ i, π i j) = r := congrArg Prod.fst hTeq
      have h2 : (fun j => ∑ i, π i j * g i) = (fun j => r j * m_star j) := congrArg Prod.snd hTeq
      exact hno ⟨π, hnn, hpp, fun j => congrFun h1 j, fun j => congrFun h2 j⟩
    have hcentry : ∀ (i : Fin m) (j : Fin (n + 1)),
        Continuous (fun π : Fin m → Fin (n + 1) → ℝ => π i j) :=
      fun i j => (continuous_apply j).comp (continuous_apply i)
    have hRS_conv : Convex ℝ RowSimplex := by
      intro π₁ h₁ π₂ h₂ a b ha hb hab
      refine ⟨fun i j => add_nonneg (mul_nonneg ha (h₁.1 i j)) (mul_nonneg hb (h₂.1 i j)), ?_⟩
      intro i
      calc ∑ j, (a • π₁ + b • π₂) i j
          = a * (∑ j, π₁ i j) + b * (∑ j, π₂ i j) := by
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
                Finset.mul_sum]
        _ = a * p i + b * p i := by rw [h₁.2 i, h₂.2 i]
        _ = (a + b) * p i := by ring
        _ = p i := by rw [hab, one_mul]
    have hS_conv : Convex ℝ S := by
      rintro _ ⟨π₁, h₁, rfl⟩ _ ⟨π₂, h₂, rfl⟩ a b ha hb hab
      refine ⟨a • π₁ + b • π₂, hRS_conv h₁ h₂ ha hb hab, ?_⟩
      ext j
      · simp only [T, Prod.smul_fst, Prod.fst_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Finset.mul_sum, ← Finset.sum_add_distrib]
      · simp only [T, Prod.smul_snd, Prod.snd_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
    have hRS_comp : IsCompact RowSimplex := by
      have hbox : IsCompact {π : Fin m → Fin (n + 1) → ℝ | ∀ i j, π i j ∈ Set.Icc (0 : ℝ) 1} := by
        have h1 : IsCompact (Set.pi Set.univ fun _ : Fin m =>
            Set.pi Set.univ fun _ : Fin (n + 1) => Set.Icc (0 : ℝ) 1) :=
          isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
        convert h1 using 1
        ext π
        simp [Pi.le_def]
        exact ⟨fun h => ⟨fun i j => (h i j).1, fun i j => (h i j).2⟩,
          fun ⟨h1, h2⟩ i j => ⟨h1 i j, h2 i j⟩⟩
      have hsub : RowSimplex ⊆ {π | ∀ i j, π i j ∈ Set.Icc (0 : ℝ) 1} := by
        intro π hπ i j
        refine ⟨hπ.1 i j, ?_⟩
        have hle1 : π i j ≤ ∑ j', π i j' :=
          Finset.single_le_sum (f := fun j' => π i j') (fun j' _ => hπ.1 i j') (Finset.mem_univ j)
        have hle2 : p i ≤ ∑ i', p i' :=
          Finset.single_le_sum (f := fun i' => p i') (fun i' _ => hp i') (Finset.mem_univ i)
        linarith [hπ.2 i]
      have hcl1 : IsClosed {π : Fin m → Fin (n + 1) → ℝ | ∀ i j, 0 ≤ π i j} := by
        have : {π : Fin m → Fin (n + 1) → ℝ | ∀ i j, 0 ≤ π i j} =
            ⋂ i, ⋂ j, {π : Fin m → Fin (n + 1) → ℝ | 0 ≤ π i j} := by ext; simp
        rw [this]
        exact isClosed_iInter fun i => isClosed_iInter fun j =>
          isClosed_le continuous_const (hcentry i j)
      have hcl2 : IsClosed {π : Fin m → Fin (n + 1) → ℝ | ∀ i, ∑ j, π i j = p i} := by
        have : {π : Fin m → Fin (n + 1) → ℝ | ∀ i, ∑ j, π i j = p i} =
            ⋂ i, {π : Fin m → Fin (n + 1) → ℝ | ∑ j, π i j = p i} := by ext; simp
        rw [this]
        exact isClosed_iInter fun i =>
          isClosed_eq (continuous_finsetSum _ fun j _ => hcentry i j) continuous_const
      exact hbox.of_isClosed_subset (hcl1.inter hcl2) hsub
    have hT_cont : Continuous T := by
      refine Continuous.prodMk ?_ ?_
      · exact continuous_pi fun j => continuous_finsetSum _ fun i _ => hcentry i j
      · exact continuous_pi fun j =>
          continuous_finsetSum _ fun i _ => (hcentry i j).mul continuous_const
    have hS_closed : IsClosed S := (hRS_comp.image hT_cont).isClosed
    -- Separate `target` from the closed convex set `S` via Hahn-Banach
    obtain ⟨L, u, hLt, hLu⟩ :=
      geometric_hahn_banach_point_closed hS_conv hS_closed hnot_mem
    let β : Fin (n + 1) → ℝ := fun j => L (Pi.single j (1 : ℝ), 0)
    let γ : Fin (n + 1) → ℝ := fun j => L (0, Pi.single j (1 : ℝ))
    have hL_eq : ∀ ab : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ),
        L ab = ∑ j : Fin (n + 1), (β j * ab.1 j + γ j * ab.2 j) := by
      intro ab
      have hdecomp : ab =
          (∑ j : Fin (n + 1), ab.1 j • (Pi.single j (1 : ℝ), (0 : Fin (n + 1) → ℝ))) +
          (∑ j : Fin (n + 1), ab.2 j • ((0 : Fin (n + 1) → ℝ), Pi.single j (1 : ℝ))) := by
        ext j
        · simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
        · simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hdecomp]
      rw [map_add, map_sum, map_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      simp only [β, γ]
      ring
    -- Define the convex piecewise-affine test function `φ(t) = max_j (-β j - γ j * t)`
    let φ : ℝ → ℝ :=
      fun t => Finset.univ.sup' Finset.univ_nonempty (fun j : Fin (n + 1) => -(β j) - γ j * t)
    have hφ_conv : ConvexOn ℝ Set.univ φ := by
      refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
      simp only [φ, smul_eq_mul]
      refine Finset.sup'_le Finset.univ_nonempty _ fun j _ => ?_
      have hle_x : -(β j) - γ j * x ≤
          Finset.univ.sup' Finset.univ_nonempty (fun k => -(β k) - γ k * x) :=
        Finset.le_sup' (f := fun k => -(β k) - γ k * x) (Finset.mem_univ j)
      have hle_y : -(β j) - γ j * y ≤
          Finset.univ.sup' Finset.univ_nonempty (fun k => -(β k) - γ k * y) :=
        Finset.le_sup' (f := fun k => -(β k) - γ k * y) (Finset.mem_univ j)
      have haff : -(β j) - γ j * (a * x + b * y) =
          a * (-(β j) - γ j * x) + b * (-(β j) - γ j * y) := by
        have : -(β j) = (a + b) * (-(β j)) := by rw [hab, one_mul]
        linarith
      rw [haff]
      exact add_le_add (mul_le_mul_of_nonneg_left hle_x ha) (mul_le_mul_of_nonneg_left hle_y hb)
    -- For each `i`, pick a maximizing state `j_opt i` attaining `φ (g i)`
    have hex : ∀ i : Fin m, ∃ j : Fin (n + 1), -(β j) - γ j * g i = φ (g i) := by
      intro i
      obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (fun j : Fin (n + 1) => -(β j) - γ j * g i)
      exact ⟨j, hj.symm⟩
    choose j_opt hj_opt using hex
    let π₀ : Fin m → Fin (n + 1) → ℝ := fun i j => if j = j_opt i then p i else 0
    have hπ₀_mem : π₀ ∈ RowSimplex := by
      refine ⟨fun i j => ?_, fun i => ?_⟩
      · unfold π₀; split_ifs <;> [exact hp i; exact le_refl 0]
      · unfold π₀; simp
    have hsep : L target < L (T π₀) := lt_trans hLt (hLu (T π₀) ⟨π₀, hπ₀_mem, rfl⟩)
    rw [hL_eq target, hL_eq (T π₀)] at hsep
    -- Evaluate `L (T π₀) = - sum_i p_i * φ(g_i)`
    have hL_pi0 : ∑ j : Fin (n + 1), (β j * (T π₀).1 j + γ j * (T π₀).2 j) =
        -(∑ i : Fin m, p i * φ (g i)) := by
      simp only [T]
      have hre : ∑ j : Fin (n + 1), (β j * (∑ i, π₀ i j) + γ j * (∑ i, π₀ i j * g i)) =
          ∑ i : Fin m, ∑ j : Fin (n + 1), π₀ i j * (β j + γ j * g i) := by
        simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [hre, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [π₀]
      rw [Finset.sum_eq_single (j_opt i)]
      · simp only [↓reduceIte]
        rw [← hj_opt i]
        ring
      · intro j _ hj; simp [hj]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    -- Bound `L target >= - sum_j r_j * φ(m_star j)`
    have hL_target : -(∑ j : Fin (n + 1), r j * φ (m_star j)) ≤
        ∑ j : Fin (n + 1), (β j * target.1 j + γ j * target.2 j) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      have hle : -(β j) - γ j * m_star j ≤ φ (m_star j) :=
        Finset.le_sup' (f := fun k => -(β k) - γ k * m_star j) (Finset.mem_univ j)
      have hmul := mul_le_mul_of_nonneg_left hle (hr_pos j).le
      simp only [target]
      linarith
    have hcx_phi := hcx φ hφ_conv
    linarith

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
#print axioms Nicolai2026.strassen_finite_iff
#print axioms Nicolai2026.nonlinear_strictly_tighter_witness
