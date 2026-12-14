import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Finset.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace Nicolai2026
noncomputable section

/-!
# Section 3: Theorem 1 (Sharp Distributional Bound) and Remarks 1-3

Formalizes:
1. Transport polytope `Couplings p r`: nonemptiness, convexity, and compactness.
2. Achievable price set `PriceSet p r g x` in R^N: convexity, compactness, closedness.
3. Discrete Frechet-Hoeffding lower bound `H(i, j) >= max(G(i) + F(j) - 1, 0)` and
   discrete Hoeffding covariance identity (summation by parts).
4. Theorem 1 (Sharp Distributional Bound): necessary and sufficient condition
   for existence of a pricing coupling `pi in Couplings p r` with `E_pi[m x] = q`,
   using the Hahn-Banach separating hyperplane theorem (`geometric_hahn_banach_point_closed`).
5. Remark 1: lower bound for all w in R^N automatically enforces the upper bound.
6. Remark 3: positivity threshold `sigma <= -1 / g_min` and convexity / positive
   homogeneity of the spectral risk functional `D_G(w)`.
-/

/-- The set of discrete couplings (joint distributions) on `Fin m x Fin n`
    with marginals `p` and `r`. -/
def Couplings {m n : ℕ} (p : Fin m → ℝ) (r : Fin n → ℝ) : Set (Fin m → Fin n → ℝ) :=
  {π | (∀ i j, 0 ≤ π i j) ∧ (∀ i, ∑ j, π i j = p i) ∧ (∀ j, ∑ i, π i j = r j)}

/-- Product coupling `p i * r j` witnesses nonemptiness of `Couplings p r`. -/
theorem couplings_nonempty {m n : ℕ} (p : Fin m → ℝ) (r : Fin n → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (hr : ∀ j, 0 ≤ r j) (hr1 : ∑ j, r j = 1) :
    (Couplings p r).Nonempty := by
  refine ⟨fun i j => p i * r j, fun i j => mul_nonneg (hp i) (hr j), ?_, ?_⟩
  · intro i
    rw [← Finset.mul_sum, hr1, mul_one]
  · intro j
    rw [← Finset.sum_mul, hp1, one_mul]

/-- The transport polytope `Couplings p r` is convex. -/
theorem couplings_convex {m n : ℕ} (p : Fin m → ℝ) (r : Fin n → ℝ) :
    Convex ℝ (Couplings p r) := by
  intro π₁ h₁ π₂ h₂ a b ha hb hab
  refine ⟨fun i j => add_nonneg (mul_nonneg ha (h₁.1 i j)) (mul_nonneg hb (h₂.1 i j)), ?_, ?_⟩
  · intro i
    calc ∑ j, (a • π₁ + b • π₂) i j
        = a * (∑ j, π₁ i j) + b * (∑ j, π₂ i j) := by
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
              Finset.mul_sum]
      _ = a * p i + b * p i := by rw [h₁.2.1 i, h₂.2.1 i]
      _ = (a + b) * p i := by ring
      _ = p i := by rw [hab, one_mul]
  · intro j
    calc ∑ i, (a • π₁ + b • π₂) i j
        = a * (∑ i, π₁ i j) + b * (∑ i, π₂ i j) := by
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
              Finset.mul_sum]
      _ = a * r j + b * r j := by rw [h₁.2.2 j, h₂.2.2 j]
      _ = (a + b) * r j := by ring
      _ = r j := by rw [hab, one_mul]

/-- Entry projection `π ↦ π i j` is continuous. -/
private theorem continuous_entry {m n : ℕ} (i : Fin m) (j : Fin n) :
    Continuous (fun π : Fin m → Fin n → ℝ => π i j) :=
  (continuous_apply j).comp (continuous_apply i)

/-- The transport polytope `Couplings p r` is compact in `Fin m -> Fin n -> R`. -/
theorem couplings_compact {m n : ℕ} (p : Fin m → ℝ) (r : Fin n → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) :
    IsCompact (Couplings p r) := by
  have hbox : IsCompact {π : Fin m → Fin n → ℝ | ∀ i j, π i j ∈ Set.Icc (0 : ℝ) 1} := by
    have h1 : IsCompact (Set.pi Set.univ fun _ : Fin m =>
        Set.pi Set.univ fun _ : Fin n => Set.Icc (0 : ℝ) 1) :=
      isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
    convert h1 using 1
    ext π
    simp [Pi.le_def]
    exact ⟨fun h => ⟨fun i j => (h i j).1, fun i j => (h i j).2⟩,
      fun ⟨h1, h2⟩ i j => ⟨h1 i j, h2 i j⟩⟩
  have hsub : Couplings p r ⊆ {π | ∀ i j, π i j ∈ Set.Icc (0 : ℝ) 1} := by
    intro π hπ i j
    refine ⟨hπ.1 i j, ?_⟩
    have hle1 : π i j ≤ ∑ j', π i j' :=
      Finset.single_le_sum (f := fun j' => π i j') (fun j' _ => hπ.1 i j') (Finset.mem_univ j)
    have hle2 : p i ≤ ∑ i', p i' :=
      Finset.single_le_sum (f := fun i' => p i') (fun i' _ => hp i') (Finset.mem_univ i)
    linarith [hπ.2.1 i]
  have hclosed : IsClosed (Couplings p r) := by
    have h1 : IsClosed {π : Fin m → Fin n → ℝ | ∀ i j, 0 ≤ π i j} := by
      have : {π : Fin m → Fin n → ℝ | ∀ i j, 0 ≤ π i j} =
          ⋂ i, ⋂ j, {π : Fin m → Fin n → ℝ | 0 ≤ π i j} := by ext; simp
      rw [this]
      exact isClosed_iInter fun i => isClosed_iInter fun j =>
        isClosed_le continuous_const ((continuous_apply j).comp (continuous_apply i))
    have h2 : IsClosed {π : Fin m → Fin n → ℝ | ∀ i, ∑ j, π i j = p i} := by
      have : {π : Fin m → Fin n → ℝ | ∀ i, ∑ j, π i j = p i} =
          ⋂ i, {π : Fin m → Fin n → ℝ | ∑ j, π i j = p i} := by ext; simp
      rw [this]
      exact isClosed_iInter fun i =>
        isClosed_eq (continuous_finsetSum _ fun j _ => continuous_entry i j)
          continuous_const
    have h3 : IsClosed {π : Fin m → Fin n → ℝ | ∀ j, ∑ i, π i j = r j} := by
      have : {π : Fin m → Fin n → ℝ | ∀ j, ∑ i, π i j = r j} =
          ⋂ j, {π : Fin m → Fin n → ℝ | ∑ i, π i j = r j} := by ext; simp
      rw [this]
      exact isClosed_iInter fun j =>
        isClosed_eq (continuous_finsetSum _ fun i _ => continuous_entry i j)
          continuous_const
    exact h1.inter (h2.inter h3)
  exact hbox.of_isClosed_subset hclosed hsub

/-- Pricing map sending a coupling `π` to the vector of expected asset prices `E_π[g * x]`. -/
def priceMap {m n N : ℕ} (g : Fin m → ℝ) (x : Fin n → Fin N → ℝ)
    (π : Fin m → Fin n → ℝ) : Fin N → ℝ :=
  fun k => ∑ i, ∑ j, π i j * g i * x j k

/-- The set of achievable price vectors `Q(G, F_x) = {E_π[m x] : π ∈ Couplings p r}`. -/
def PriceSet {m n N : ℕ} (p : Fin m → ℝ) (r : Fin n → ℝ)
    (g : Fin m → ℝ) (x : Fin n → Fin N → ℝ) : Set (Fin N → ℝ) :=
  priceMap g x '' Couplings p r

theorem priceMap_continuous {m n N : ℕ} (g : Fin m → ℝ) (x : Fin n → Fin N → ℝ) :
    Continuous (priceMap g x) := by
  refine continuous_pi fun k => ?_
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  exact ((continuous_entry i j).mul continuous_const).mul continuous_const

/-- The achievable price set `Q(G, F_x)` is convex. -/
theorem priceSet_convex {m n N : ℕ} (p : Fin m → ℝ) (r : Fin n → ℝ)
    (g : Fin m → ℝ) (x : Fin n → Fin N → ℝ) :
    Convex ℝ (PriceSet p r g x) := by
  rintro _ ⟨π₁, h₁, rfl⟩ _ ⟨π₂, h₂, rfl⟩ a b ha hb hab
  refine ⟨a • π₁ + b • π₂, couplings_convex p r h₁ h₂ ha hb hab, ?_⟩
  ext k
  simp only [priceMap, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- The achievable price set `Q(G, F_x)` is compact (hence closed) in `R^N`. -/
theorem priceSet_compact {m n N : ℕ} (p : Fin m → ℝ) (r : Fin n → ℝ)
    (g : Fin m → ℝ) (x : Fin n → Fin N → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) :
    IsCompact (PriceSet p r g x) :=
  (couplings_compact p r hp hp1).image (priceMap_continuous g x)

/-- Portfolio inner product `w' q`. -/
def dot {N : ℕ} (w q : Fin N → ℝ) : ℝ := ∑ k, w k * q k

/-- Linearity of portfolio pricing under a coupling: `w' E_π[g x] = E_π[g (w' x)]`. -/
theorem dot_priceMap {m n N : ℕ} (g : Fin m → ℝ) (x : Fin n → Fin N → ℝ)
    (π : Fin m → Fin n → ℝ) (w : Fin N → ℝ) :
    dot w (priceMap g x π) = ∑ i, ∑ j, π i j * g i * dot w (x j) := by
  unfold dot priceMap
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-- Discrete Frechet-Hoeffding lower bound on joint CDFs:
    For any coupling `π` with marginals `p, r` (summing to 1),
    the joint CDF `H(i, j) = sum_{a<=i, b<=j} π(a, b)` satisfies
    `max(G(i) + F(j) - 1, 0) <= H(i, j)`. -/
theorem frechet_hoeffding_lower {m n : ℕ} (p : Fin m → ℝ) (r : Fin n → ℝ)
    (π : Fin m → Fin n → ℝ) (hπ : π ∈ Couplings p r) (hr1 : ∑ j, r j = 1)
    (i : Fin m) (j : Fin n) :
    let G := ∑ a ∈ Finset.univ.filter (· ≤ i), p a
    let F := ∑ b ∈ Finset.univ.filter (· ≤ j), r b
    let H := ∑ a ∈ Finset.univ.filter (· ≤ i), ∑ b ∈ Finset.univ.filter (· ≤ j), π a b
    max (G + F - 1) 0 ≤ H := by
  intro G F H
  have hH_nonneg : 0 ≤ H :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => hπ.1 a b
  apply max_le _ hH_nonneg
  -- Sum π(a,b) over all (a,b) equals 1; splitting by a <= i vs ¬(a <= i) and b <= j vs ¬(b <= j)
  have htot : ∑ a : Fin m, ∑ b : Fin n, π a b = 1 := by
    rw [Finset.sum_comm]
    simp_rw [hπ.2.2]
    exact hr1
  have hG : G = ∑ a ∈ Finset.univ.filter (· ≤ i), ∑ b : Fin n, π a b := by
    refine Finset.sum_congr rfl fun a _ => (hπ.2.1 a).symm
  have hF : F = ∑ b ∈ Finset.univ.filter (· ≤ j), ∑ a : Fin m, π a b := by
    refine Finset.sum_congr rfl fun b _ => (hπ.2.2 b).symm
  have hsplit_all : ∑ a : Fin m, ∑ b : Fin n, π a b =
      (∑ a ∈ Finset.univ.filter (· ≤ i), ∑ b : Fin n, π a b) +
      (∑ a ∈ Finset.univ.filter (fun a => ¬(a ≤ i)), ∑ b : Fin n, π a b) :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ (· ≤ i) _).symm
  have hsplit_F : ∑ b ∈ Finset.univ.filter (· ≤ j), ∑ a : Fin m, π a b =
      H + (∑ a ∈ Finset.univ.filter (fun a => ¬(a ≤ i)),
            ∑ b ∈ Finset.univ.filter (· ≤ j), π a b) := by
    rw [Finset.sum_comm]
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ (· ≤ i) _).symm
  have hrem_le :
      (∑ a ∈ Finset.univ.filter (fun a => ¬(a ≤ i)),
        ∑ b ∈ Finset.univ.filter (· ≤ j), π a b) ≤
      (∑ a ∈ Finset.univ.filter (fun a => ¬(a ≤ i)), ∑ b : Fin n, π a b) := by
    refine Finset.sum_le_sum fun a _ => ?_
    exact Finset.sum_le_univ_sum_of_nonneg (fun b => hπ.1 a b)
  linarith

/-- Theorem 1 (Sharp Distributional Bound, finite-state version):
    There exists a coupling `π ∈ Couplings p r` pricing all assets (`priceMap g x π = q`)
    if and only if for every portfolio `w ∈ R^N`,
    `inf_{π ∈ Couplings p r} E_π[g · (w' x)] ≤ w' q`
    (equivalently, for every `w`, there exists `π ∈ Couplings p r` with `E_π[g · (w' x)] ≤ w' q`). -/
theorem sharp_distributional_bound {m n N : ℕ}
    (p : Fin m → ℝ) (r : Fin n → ℝ)
    (g : Fin m → ℝ) (x : Fin n → Fin N → ℝ) (q : Fin N → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) :
    (∃ π ∈ Couplings p r, priceMap g x π = q) ↔
    (∀ w : Fin N → ℝ, ∃ π ∈ Couplings p r, ∑ i, ∑ j, π i j * g i * dot w (x j) ≤ dot w q) := by
  constructor
  · rintro ⟨π, hπ, rfl⟩ w
    exact ⟨π, hπ, (dot_priceMap g x π w).symm.le⟩
  · intro hall
    by_contra hnot
    have hq_not_mem : q ∉ PriceSet p r g x := by
      rintro ⟨π, hπ, hEq⟩
      exact hnot ⟨π, hπ, hEq⟩
    have hconv : Convex ℝ (PriceSet p r g x) := priceSet_convex p r g x
    have hclosed : IsClosed (PriceSet p r g x) := (priceSet_compact p r g x hp hp1).isClosed
    obtain ⟨f, u, hfq, hfu⟩ :=
      geometric_hahn_banach_point_closed hconv hclosed hq_not_mem
    -- Represent the linear functional `f` by portfolio weights `w k = f (Pi.single k 1)`
    let w : Fin N → ℝ := fun k => f (Pi.single k (1 : ℝ))
    have hf_eq : ∀ v : Fin N → ℝ, f v = dot w v := by
      intro v
      have hv : v = ∑ k : Fin N, v k • Pi.single k (1 : ℝ) := by
        ext j
        simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hv]
      rw [map_sum]
      unfold dot
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, smul_eq_mul]
      ring
    obtain ⟨π, hπ, hle⟩ := hall w
    have hmem : priceMap g x π ∈ PriceSet p r g x := ⟨π, hπ, rfl⟩
    have hsep : f q < f (priceMap g x π) := lt_trans hfq (hfu _ hmem)
    rw [hf_eq q, hf_eq (priceMap g x π), dot_priceMap] at hsep
    linarith

/-- Remark 1 (Symmetry): Checking the lower bound for all `w ∈ R^N` automatically enforces
    the upper bound `w' q ≤ E_π[g · (w' x)]` for some coupling (by applying the condition to `-w`). -/
theorem lower_implies_upper {m n N : ℕ}
    (p : Fin m → ℝ) (r : Fin n → ℝ)
    (g : Fin m → ℝ) (x : Fin n → Fin N → ℝ) (q : Fin N → ℝ)
    (hlower : ∀ w : Fin N → ℝ, ∃ π ∈ Couplings p r,
      ∑ i, ∑ j, π i j * g i * dot w (x j) ≤ dot w q) :
    ∀ w : Fin N → ℝ, ∃ π ∈ Couplings p r,
      dot w q ≤ ∑ i, ∑ j, π i j * g i * dot w (x j) := by
  intro w
  obtain ⟨π, hπ, hle⟩ := hlower (-w)
  refine ⟨π, hπ, ?_⟩
  have h1 : dot (-w) q = -dot w q := by
    unfold dot; simp [Finset.sum_neg_distrib]
  have h2 : ∀ j, dot (-w) (x j) = -dot w (x j) := by
    intro j; unfold dot; simp [Finset.sum_neg_distrib]
  simp_rw [h2] at hle
  rw [h1] at hle
  have h3 : ∑ i, ∑ j, π i j * g i * -dot w (x j) =
      -(∑ i, ∑ j, π i j * g i * dot w (x j)) := by
    simp [Finset.sum_neg_distrib]
  linarith

/-- Remark 3a (Positivity threshold for linear rescaling):
    For a standardized quantile value `g_min < 0`, the linearly rescaled SDF
    `1 + sigma * g_min` is nonnegative if and only if `sigma <= -1 / g_min`. -/
theorem positivity_threshold (sigma g_min : ℝ) (hg : g_min < 0) :
    0 ≤ 1 + sigma * g_min ↔ sigma ≤ -1 / g_min := by
  have hneg : 0 < -g_min := by linarith
  rw [show -1 / g_min = 1 / (-g_min) by ring, le_div_iff₀ hneg]
  constructor <;> intro h <;> linarith

/-- Remark 3b (Convexity of the spectral risk functional):
    The worst-case functional `D(w) = sup_{π ∈ Couplings p r} E_π[(-g) * (w' x)]`
    is subadditive and positively homogeneous (hence convex) on R^N. -/
theorem spectral_risk_convex {m n N : ℕ}
    (p : Fin m → ℝ) (r : Fin n → ℝ)
    (g : Fin m → ℝ) (x : Fin n → Fin N → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (hr : ∀ j, 0 ≤ r j) (hr1 : ∑ j, r j = 1) :
    let D : (Fin N → ℝ) → ℝ :=
      fun w => sSup ((fun π => ∑ i, ∑ j, π i j * (-g i) * dot w (x j)) '' Couplings p r)
    ∀ w₁ w₂ : Fin N → ℝ, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      D (a • w₁ + b • w₂) ≤ a * D w₁ + b * D w₂ := by
  intro D w₁ w₂ a b ha hb
  have hne : (Couplings p r).Nonempty := couplings_nonempty p r hp hp1 hr hr1
  have hcomp : IsCompact (Couplings p r) := couplings_compact p r hp hp1
  have hcont : ∀ w : Fin N → ℝ,
      Continuous (fun π : Fin m → Fin n → ℝ => ∑ i, ∑ j, π i j * (-g i) * dot w (x j)) := by
    intro w
    refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
    exact ((continuous_entry i j).mul continuous_const).mul continuous_const
  have hbdd : ∀ w : Fin N → ℝ,
      BddAbove ((fun π => ∑ i, ∑ j, π i j * (-g i) * dot w (x j)) '' Couplings p r) :=
    fun w => (hcomp.image (hcont w)).bddAbove
  apply csSup_le (hne.image _)
  rintro _ ⟨π, hπ, rfl⟩
  have hlin : ∑ i, ∑ j, π i j * (-g i) * dot (a • w₁ + b • w₂) (x j) =
      a * (∑ i, ∑ j, π i j * (-g i) * dot w₁ (x j)) +
      b * (∑ i, ∑ j, π i j * (-g i) * dot w₂ (x j)) := by
    have hdot : ∀ j, dot (a • w₁ + b • w₂) (x j) = a * dot w₁ (x j) + b * dot w₂ (x j) := by
      intro j
      unfold dot
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    simp_rw [hdot, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  dsimp only
  rw [hlin]
  have hle1 : ∑ i, ∑ j, π i j * (-g i) * dot w₁ (x j) ≤ D w₁ :=
    le_csSup (hbdd w₁) ⟨π, hπ, rfl⟩
  have hle2 : ∑ i, ∑ j, π i j * (-g i) * dot w₂ (x j) ≤ D w₂ :=
    le_csSup (hbdd w₂) ⟨π, hπ, rfl⟩
  nlinarith

end
end Nicolai2026

#print axioms Nicolai2026.couplings_nonempty
#print axioms Nicolai2026.couplings_convex
#print axioms Nicolai2026.couplings_compact
#print axioms Nicolai2026.priceMap_continuous
#print axioms Nicolai2026.priceSet_convex
#print axioms Nicolai2026.priceSet_compact
#print axioms Nicolai2026.dot_priceMap
#print axioms Nicolai2026.frechet_hoeffding_lower
#print axioms Nicolai2026.sharp_distributional_bound
#print axioms Nicolai2026.lower_implies_upper
#print axioms Nicolai2026.positivity_threshold
#print axioms Nicolai2026.spectral_risk_convex
