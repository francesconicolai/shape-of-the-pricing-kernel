import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Fin.Tuple.Sort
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

/-- Discrete summation by parts on `Fin (k + 1)`:
    `sum_{i=0}^k a_i * x_i = x_k * (sum_{i=0}^k a_i) - sum_{i=0}^{k-1} (x_{i+1} - x_i) * (sum_{t <= i} a_t)`. -/
theorem sum_by_parts {k : ℕ} (a x : Fin (k + 1) → ℝ) :
    ∑ i : Fin (k + 1), a i * x i =
      x (Fin.last k) * (∑ i : Fin (k + 1), a i) -
      ∑ i : Fin k, (x i.succ - x i.castSucc) *
        (∑ t ∈ Finset.univ.filter (· ≤ i.castSucc), a t) := by
  induction k with
  | zero =>
    simp
    ring
  | succ k ih =>
    -- Split off the last term `Fin.last (k + 1)` on the LHS
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc (f := a)]
    have hih := ih (fun i => a i.castSucc) (fun i => x i.castSucc)
    rw [Fin.sum_univ_castSucc (f := fun i : Fin (k + 1) =>
      (x i.succ - x i.castSucc) * ∑ t ∈ Finset.univ.filter (· ≤ i.castSucc), a t)]
    have hfilt : ∀ i : Fin k,
        (∑ t ∈ Finset.univ.filter (· ≤ i.castSucc.castSucc), a t) =
        ∑ t ∈ Finset.univ.filter (· ≤ i.castSucc), a t.castSucc := by
      intro i
      rw [Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_castSucc]
      have hnot : ¬ (Fin.last (k + 1) ≤ i.castSucc.castSucc) := by
        intro hle
        have : k + 1 ≤ i.val := hle
        omega
      simp only [hnot, ↓reduceIte, add_zero]
      refine Finset.sum_congr rfl fun t _ => ?_
      have hiff : t.castSucc ≤ i.castSucc.castSucc ↔ t ≤ i.castSucc := Iff.rfl
      simp [hiff]
    have hfilt_last :
        (∑ t ∈ Finset.univ.filter (· ≤ (Fin.last k).castSucc), a t) =
        ∑ t : Fin (k + 1), a t.castSucc := by
      rw [Finset.sum_filter, Fin.sum_univ_castSucc]
      have hnot : ¬ (Fin.last (k + 1) ≤ (Fin.last k).castSucc) := by
        intro hle
        have : k + 1 ≤ k := hle
        omega
      simp only [hnot, ↓reduceIte, add_zero]
      refine Finset.sum_congr rfl fun t _ => ?_
      have hle : t.castSucc ≤ (Fin.last k).castSucc := by
        show t.val ≤ k; exact Nat.le_of_lt_succ t.isLt
      simp [hle]
    have hsum_eq :
        ∑ i : Fin k, (x i.castSucc.succ - x i.castSucc.castSucc) *
          ∑ t ∈ Finset.univ.filter (· ≤ i.castSucc.castSucc), a t =
        ∑ i : Fin k, (x i.succ.castSucc - x i.castSucc.castSucc) *
          ∑ t ∈ Finset.univ.filter (· ≤ i.castSucc), a t.castSucc := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hfilt i]
      rfl
    rw [hsum_eq, hfilt_last]
    have hlast_eq : (Fin.last k).succ = Fin.last (k + 1) := rfl
    rw [hlast_eq]
    linarith

/-- Discrete Hoeffding covariance identity (2D summation by parts):
    For any coupling `π` with marginals `p, r` on `Fin (m + 1) x Fin (n + 1)` (with `sum r = 1`),
    writing `H(i, j) = sum_{a <= i, b <= j} π(a, b)`:
      `sum_{i,j} π(i,j) * g(i) * y(j)
         = g_last * E_r[y] + y_last * E_p[g] - g_last * y_last
           + sum_{i < m} sum_{j < n} (g_{i+1} - g_i) * (y_{j+1} - y_j) * H(i, j)`. -/
theorem discrete_hoeffding_identity {m n : ℕ}
    (p : Fin (m + 1) → ℝ) (r : Fin (n + 1) → ℝ)
    (g : Fin (m + 1) → ℝ) (y : Fin (n + 1) → ℝ)
    (π : Fin (m + 1) → Fin (n + 1) → ℝ) (hπ : π ∈ Couplings p r)
    (hr1 : ∑ j, r j = 1) :
    ∑ i, ∑ j, π i j * g i * y j =
      g (Fin.last m) * (∑ j, r j * y j) +
      y (Fin.last n) * (∑ i, p i * g i) -
      g (Fin.last m) * y (Fin.last n) +
      ∑ i : Fin m, ∑ j : Fin n,
        (g i.succ - g i.castSucc) * (y j.succ - y j.castSucc) *
          (∑ a ∈ Finset.univ.filter (· ≤ i.castSucc),
            ∑ b ∈ Finset.univ.filter (· ≤ j.castSucc), π a b) := by
  -- Step 1: Apply 1D summation by parts in `j` for each fixed `i`
  have hstep1 : ∀ i, ∑ j, π i j * y j =
      y (Fin.last n) * p i -
      ∑ j : Fin n, (y j.succ - y j.castSucc) *
        (∑ b ∈ Finset.univ.filter (· ≤ j.castSucc), π i b) := by
    intro i
    rw [sum_by_parts (fun j => π i j) y, hπ.2.1 i]
  have h1 : ∑ i, ∑ j, π i j * g i * y j =
      y (Fin.last n) * (∑ i, p i * g i) -
      ∑ j : Fin n, (y j.succ - y j.castSucc) *
        (∑ i, (∑ b ∈ Finset.univ.filter (· ≤ j.castSucc), π i b) * g i) := by
    have hlhs : ∑ i, ∑ j, π i j * g i * y j = ∑ i, g i * (∑ j, π i j * y j) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hlhs]
    simp_rw [hstep1, mul_sub, Finset.sum_sub_distrib]
    congr 1
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    · simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by ring
  -- Step 2: Apply 1D summation by parts in `i` for each fixed `j : Fin n`
  have hstep2 : ∀ j : Fin n,
      ∑ i, (∑ b ∈ Finset.univ.filter (· ≤ j.castSucc), π i b) * g i =
      g (Fin.last m) * (∑ b ∈ Finset.univ.filter (· ≤ j.castSucc), r b) -
      ∑ i : Fin m, (g i.succ - g i.castSucc) *
        (∑ a ∈ Finset.univ.filter (· ≤ i.castSucc),
          ∑ b ∈ Finset.univ.filter (· ≤ j.castSucc), π a b) := by
    intro j
    rw [sum_by_parts (fun i => ∑ b ∈ Finset.univ.filter (· ≤ j.castSucc), π i b) g]
    congr 1
    rw [Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun b _ => hπ.2.2 b
  -- Step 3: Apply 1D summation by parts to `sum_j r j * y j`
  have hEy : ∑ j, r j * y j =
      y (Fin.last n) -
      ∑ j : Fin n, (y j.succ - y j.castSucc) *
        (∑ b ∈ Finset.univ.filter (· ≤ j.castSucc), r b) := by
    rw [sum_by_parts r y, hr1, mul_one]
  have h2 :
      ∑ j : Fin n, (y j.succ - y j.castSucc) *
        (∑ i, (∑ b ∈ Finset.univ.filter (· ≤ j.castSucc), π i b) * g i) =
      (∑ j : Fin n, (y j.succ - y j.castSucc) *
        (g (Fin.last m) * ∑ b ∈ Finset.univ.filter (· ≤ j.castSucc), r b)) -
      (∑ j : Fin n, (y j.succ - y j.castSucc) *
        ∑ i : Fin m, (g i.succ - g i.castSucc) *
          (∑ a ∈ Finset.univ.filter (· ≤ i.castSucc),
            ∑ b ∈ Finset.univ.filter (· ≤ j.castSucc), π a b)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hstep2 j, mul_sub]
  rw [h1, h2]
  have hcomm :
      ∑ j : Fin n, (y j.succ - y j.castSucc) *
        ∑ i : Fin m, (g i.succ - g i.castSucc) *
          (∑ a ∈ Finset.univ.filter (· ≤ i.castSucc),
            ∑ b ∈ Finset.univ.filter (· ≤ j.castSucc), π a b) =
      ∑ i : Fin m, ∑ j : Fin n,
        (g i.succ - g i.castSucc) * (y j.succ - y j.castSucc) *
          (∑ a ∈ Finset.univ.filter (· ≤ i.castSucc),
            ∑ b ∈ Finset.univ.filter (· ≤ j.castSucc), π a b) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hcomm, hEy]
  have hmul : g (Fin.last m) *
      (y (Fin.last n) - ∑ j : Fin n, (y j.succ - y j.castSucc) *
        ∑ b ∈ Finset.univ.filter (· ≤ j.castSucc), r b) =
      g (Fin.last m) * y (Fin.last n) -
      ∑ j : Fin n, (y j.succ - y j.castSucc) *
        (g (Fin.last m) * ∑ b ∈ Finset.univ.filter (· ≤ j.castSucc), r b) := by
    rw [mul_sub, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hmul]
  linarith

/-- Countermonotonic lower bound (Hardy-Littlewood-Polya / Frechet-Hoeffding):
    For sorted `g` and `y` (`Monotone g`, `Monotone y`), ANY coupling `π ∈ Couplings p r`
    satisfies `E_π[g * y] >= E_{FH-}[g * y]`, where the right-hand side is the explicit
    Frechet-Hoeffding lower quantile integral evaluated using `max(G(i) + F(j) - 1, 0)`. -/
theorem countermonotonic_lower_bound {m n : ℕ}
    (p : Fin (m + 1) → ℝ) (r : Fin (n + 1) → ℝ)
    (g : Fin (m + 1) → ℝ) (y : Fin (n + 1) → ℝ)
    (hg : Monotone g) (hy : Monotone y)
    (π : Fin (m + 1) → Fin (n + 1) → ℝ) (hπ : π ∈ Couplings p r)
    (hr1 : ∑ j, r j = 1) :
    g (Fin.last m) * (∑ j, r j * y j) +
    y (Fin.last n) * (∑ i, p i * g i) -
    g (Fin.last m) * y (Fin.last n) +
    ∑ i : Fin m, ∑ j : Fin n,
      (g i.succ - g i.castSucc) * (y j.succ - y j.castSucc) *
        max ((∑ a ∈ Finset.univ.filter (· ≤ i.castSucc), p a) +
             (∑ b ∈ Finset.univ.filter (· ≤ j.castSucc), r b) - 1) 0 ≤
    ∑ i, ∑ j, π i j * g i * y j := by
  rw [discrete_hoeffding_identity p r g y π hπ hr1]
  have hsum_le :
      ∑ i : Fin m, ∑ j : Fin n,
        (g i.succ - g i.castSucc) * (y j.succ - y j.castSucc) *
          max ((∑ a ∈ Finset.univ.filter (· ≤ i.castSucc), p a) +
               (∑ b ∈ Finset.univ.filter (· ≤ j.castSucc), r b) - 1) 0 ≤
      ∑ i : Fin m, ∑ j : Fin n,
        (g i.succ - g i.castSucc) * (y j.succ - y j.castSucc) *
          (∑ a ∈ Finset.univ.filter (· ≤ i.castSucc),
            ∑ b ∈ Finset.univ.filter (· ≤ j.castSucc), π a b) := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    have hdg : 0 ≤ g i.succ - g i.castSucc :=
      sub_nonneg.mpr (hg (Nat.le_succ i.val))
    have hdy : 0 ≤ y j.succ - y j.castSucc :=
      sub_nonneg.mpr (hy (Nat.le_succ j.val))
    exact mul_le_mul_of_nonneg_left
      (frechet_hoeffding_lower p r π hπ hr1 i.castSucc j.castSucc)
      (mul_nonneg hdg hdy)
  linarith

/-- Antitonic permutation coupling on equal-weight empirical distributions (`m = n = T + 1`):
    `π*(i, j) = 1 / (T + 1)` if `j = Fin.rev i`, else `0`.
    This coupling belongs to `Couplings (1/(T+1)) (1/(T+1))`, attains the exact sorted
    countermonotonic inner product `(1 / (T + 1)) * sum_k g(rev k) * y(k)`, and
    minimizes `E_π[g * y]` over all couplings when `g` and `y` are sorted. -/
def antitonicCoupling (T : ℕ) : Fin (T + 1) → Fin (T + 1) → ℝ :=
  fun i j => if j = i.rev then 1 / ((T + 1 : ℕ) : ℝ) else 0

theorem antitonicCoupling_mem (T : ℕ) :
    antitonicCoupling T ∈
      Couplings (fun _ : Fin (T + 1) => 1 / ((T + 1 : ℕ) : ℝ))
                (fun _ : Fin (T + 1) => 1 / ((T + 1 : ℕ) : ℝ)) := by
  refine ⟨fun i j => ?_, fun i => ?_, fun j => ?_⟩
  · unfold antitonicCoupling
    split_ifs <;> positivity
  · unfold antitonicCoupling
    simp
  · unfold antitonicCoupling
    have : ∀ i : Fin (T + 1), (j = i.rev) ↔ (i = j.rev) := by
      intro i
      constructor
      · intro h; rw [h, Fin.rev_rev]
      · intro h; rw [h, Fin.rev_rev]
    simp_rw [this]
    simp

/-- Empirical equal-weight Hardy-Littlewood rearrangement theorem:
    For sorted `g` and `y` on `T + 1` equiprobable states, EVERY coupling `π` satisfies
      `(1 / (T + 1)) * sum_k g(rev k) * y(k) <= sum_{i,j} π(i,j) * g(i) * y(j)`,
    and equality is attained by `antitonicCoupling T`. -/
theorem empirical_rearrangement_min {T : ℕ}
    (g y : Fin (T + 1) → ℝ) (hg : Monotone g) (hy : Monotone y)
    (π : Fin (T + 1) → Fin (T + 1) → ℝ)
    (hπ : π ∈ Couplings (fun _ : Fin (T + 1) => 1 / ((T + 1 : ℕ) : ℝ))
                        (fun _ : Fin (T + 1) => 1 / ((T + 1 : ℕ) : ℝ))) :
    (1 / ((T + 1 : ℕ) : ℝ)) * (∑ k : Fin (T + 1), g k.rev * y k) ≤
      ∑ i, ∑ j, π i j * g i * y j := by
  let u : Fin (T + 1) → ℝ := fun _ => 1 / ((T + 1 : ℕ) : ℝ)
  have hu1 : ∑ j : Fin (T + 1), u j = 1 := by
    simp only [u, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hT : ((T + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hT]
  have hpi_star := antitonicCoupling_mem T
  have hval : ∑ i, ∑ j, antitonicCoupling T i j * g i * y j =
      (1 / ((T + 1 : ℕ) : ℝ)) * (∑ k : Fin (T + 1), g k.rev * y k) := by
    have hinner : ∀ i : Fin (T + 1),
        ∑ j : Fin (T + 1), antitonicCoupling T i j * g i * y j =
        (1 / ((T + 1 : ℕ) : ℝ)) * (g i * y i.rev) := by
      intro i
      unfold antitonicCoupling
      simp [mul_assoc]
    simp_rw [hinner, ← Finset.mul_sum]
    congr 1
    exact Fintype.sum_equiv Fin.revPerm _ _ (fun i => by simp [Fin.revPerm])
  rw [← hval]
  -- Show `antitonicCoupling T` attains the exact Frechet-Hoeffding lower bound at every (i, j)
  have hH_star : ∀ (i j : Fin T),
      (∑ a ∈ Finset.univ.filter (· ≤ i.castSucc),
        ∑ b ∈ Finset.univ.filter (· ≤ j.castSucc), antitonicCoupling T a b) =
      max ((∑ a ∈ Finset.univ.filter (· ≤ i.castSucc), u a) +
           (∑ b ∈ Finset.univ.filter (· ≤ j.castSucc), u b) - 1) 0 := by
    intro i j
    have hcard_u : ∀ k : Fin (T + 1),
        (∑ a ∈ Finset.univ.filter (· ≤ k), u a) = ((k.val + 1 : ℕ) : ℝ) / ((T + 1 : ℕ) : ℝ) := by
      intro k
      simp only [u, Finset.sum_const, nsmul_eq_mul, mul_one_div]
      congr 1
      have hcard : (Finset.univ.filter (fun a : Fin (T + 1) => a ≤ k)).card = k.val + 1 := by
        have : Finset.univ.filter (fun a : Fin (T + 1) => a ≤ k) = Finset.Iic k := by
          ext a; simp
        rw [this, Fin.card_Iic]
      exact_mod_cast hcard
    rw [hcard_u i.castSucc, hcard_u j.castSucc]
    -- Count how many `a <= i` have `a.rev <= j` (i.e. `T - a <= j`, i.e. `T - j <= a <= i`)
    have hcount :
        (∑ a ∈ Finset.univ.filter (· ≤ i.castSucc),
          ∑ b ∈ Finset.univ.filter (· ≤ j.castSucc), antitonicCoupling T a b) =
        (((Finset.univ.filter (fun a : Fin (T + 1) => a ≤ i.castSucc ∧ a.rev ≤ j.castSucc)).card : ℕ) : ℝ) /
          ((T + 1 : ℕ) : ℝ) := by
      have h1 : ∀ a : Fin (T + 1),
          (∑ b ∈ Finset.univ.filter (· ≤ j.castSucc), antitonicCoupling T a b) =
          if a.rev ≤ j.castSucc then 1 / ((T + 1 : ℕ) : ℝ) else 0 := by
        intro a
        unfold antitonicCoupling
        by_cases h : a.rev ≤ j.castSucc
        · rw [if_pos h]
          rw [Finset.sum_eq_single a.rev]
          · simp
          · intro b _ hb; simp [hb]
          · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ a.rev, h⟩) hnot
        · rw [if_neg h]
          refine Finset.sum_eq_zero fun b hb => ?_
          have hbj : b ≤ j.castSucc := (Finset.mem_filter.mp hb).2
          have hne : b ≠ a.rev := fun heq => h (heq ▸ hbj)
          simp [hne]
      simp_rw [h1, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
        nsmul_eq_mul, mul_one_div]
      congr 1
      rw [Finset.filter_filter]
    rw [hcount]
    have hTpos : (0 : ℝ) < ((T + 1 : ℕ) : ℝ) := by positivity
    have hcard_nat :
        (Finset.univ.filter (fun a : Fin (T + 1) => a ≤ i.castSucc ∧ a.rev ≤ j.castSucc)).card =
        (i.val + 1 + (j.val + 1)) - (T + 1) := by
      have hbi : (Finset.univ.filter (fun a : Fin (T + 1) => a ≤ i.castSucc ∧ a.rev ≤ j.castSucc)).card =
          (Finset.Icc (T - j.val) i.val).card := by
        refine Finset.card_bij (fun a _ => a.val) ?_ ?_ ?_
        · intro a ha
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, Fin.val_rev,
            Fin.val_castSucc] at ha
          simp only [Finset.mem_Icc]
          omega
        · intro a₁ _ a₂ _ h; exact Fin.ext h
        · intro k hk
          simp only [Finset.mem_Icc] at hk
          refine ⟨⟨k, by omega⟩, ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, Fin.val_rev,
            Fin.val_castSucc]
          omega
      rw [hbi, Nat.card_Icc]
      omega
    rw [hcard_nat]
    simp only [Fin.val_castSucc]
    by_cases hsum : T + 1 ≤ i.val + 1 + (j.val + 1)
    · have hreal : (((i.val + 1 + (j.val + 1) - (T + 1) : ℕ) : ℝ)) =
          ((i.val + 1 : ℕ) : ℝ) + ((j.val + 1 : ℕ) : ℝ) - ((T + 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub hsum]; push_cast; ring
      rw [hreal]
      have hge : 0 ≤ (((i.val + 1 : ℕ) : ℝ) / ((T + 1 : ℕ) : ℝ) +
          ((j.val + 1 : ℕ) : ℝ) / ((T + 1 : ℕ) : ℝ) - 1) := by
        rw [sub_nonneg, ← add_div, one_le_div hTpos]
        exact_mod_cast hsum
      rw [max_eq_left hge]
      field_simp [hTpos.ne']
    · have hzero : (i.val + 1 + (j.val + 1)) - (T + 1) = 0 := Nat.sub_eq_zero_of_le (by omega)
      rw [hzero, Nat.cast_zero, zero_div]
      have hle : (((i.val + 1 : ℕ) : ℝ) / ((T + 1 : ℕ) : ℝ) +
          ((j.val + 1 : ℕ) : ℝ) / ((T + 1 : ℕ) : ℝ) - 1) ≤ 0 := by
        rw [sub_nonpos, ← add_div, div_le_one hTpos]
        exact_mod_cast (by omega : i.val + 1 + (j.val + 1) ≤ T + 1)
      rw [max_eq_right hle]
  rw [discrete_hoeffding_identity u u g y (antitonicCoupling T) hpi_star hu1]
  simp_rw [hH_star]
  exact countermonotonic_lower_bound u u g y hg hy π hπ hu1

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

/-- Operational Quantile-Order Theorem 1 (empirical equal-weight version):
    Given `T + 1` equiprobable SDF quantile values `g` (sorted, `Monotone g`) and
    `T + 1` equiprobable asset payoff realizations `x : Fin (T + 1) -> Fin N -> R`,
    there exists a pricing coupling `π` with `E_π[g * x] = q` if and only if
    for every portfolio `w ∈ R^N` and any sorting permutation `σ` of `w' x`
    (`Monotone (fun k => dot w (x (σ k)))`), the computable countermonotonic inner product
    satisfies `(1 / (T + 1)) * sum_k g(rev k) * (w' x)_{σ(k)} <= w' q`. -/
theorem sharp_distributional_bound_quantile {T N : ℕ}
    (g : Fin (T + 1) → ℝ) (hg : Monotone g)
    (x : Fin (T + 1) → Fin N → ℝ) (q : Fin N → ℝ) :
    let u : Fin (T + 1) → ℝ := fun _ => 1 / ((T + 1 : ℕ) : ℝ)
    (∃ π ∈ Couplings u u, priceMap g x π = q) ↔
    (∀ (w : Fin N → ℝ) (σ : Equiv.Perm (Fin (T + 1))),
      Monotone (fun k => dot w (x (σ k))) →
      (1 / ((T + 1 : ℕ) : ℝ)) * (∑ k : Fin (T + 1), g k.rev * dot w (x (σ k))) ≤ dot w q) := by
  intro u
  have hu0 : ∀ i, 0 ≤ u i := fun _ => by unfold u; positivity
  have hu1 : ∑ i, u i = 1 := by
    simp only [u, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hT : ((T + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hT]
  rw [sharp_distributional_bound u u g x q hu0 hu1]
  constructor
  · intro hall w σ hmono
    obtain ⟨π, hπ, hle⟩ := hall w
    -- Pull back `π` along `σ` to get a coupling with sorted second marginal `y k = dot w (x (σ k))`
    let π' : Fin (T + 1) → Fin (T + 1) → ℝ := fun i k => π i (σ k)
    have hπ' : π' ∈ Couplings u u := by
      refine ⟨fun i k => hπ.1 i (σ k), fun i => ?_, fun k => hπ.2.2 (σ k)⟩
      calc ∑ k, π i (σ k) = ∑ j, π i j := Fintype.sum_equiv σ _ _ (fun _ => rfl)
        _ = u i := hπ.2.1 i
    have heq : ∑ i, ∑ k, π' i k * g i * dot w (x (σ k)) = ∑ i, ∑ j, π i j * g i * dot w (x j) := by
      refine Finset.sum_congr rfl fun i _ => Fintype.sum_equiv σ _ _ (fun _ => rfl)
    have hmin := empirical_rearrangement_min g (fun k => dot w (x (σ k))) hg hmono π' hπ'
    linarith
  · intro hquant w
    -- Pick a sorting permutation `σ` for `j ↦ dot w (x j)` using `Tuple.sort`
    let y : Fin (T + 1) → ℝ := fun j => dot w (x j)
    let σ : Equiv.Perm (Fin (T + 1)) := Tuple.sort y
    have hmono : Monotone (fun k => dot w (x (σ k))) := Tuple.monotone_sort y
    have hbound := hquant w σ hmono
    -- Push `antitonicCoupling T` forward along `σ`
    let π : Fin (T + 1) → Fin (T + 1) → ℝ := fun i j => antitonicCoupling T i (σ.symm j)
    have hπ_star := antitonicCoupling_mem T
    have hπ : π ∈ Couplings u u := by
      refine ⟨fun i j => hπ_star.1 i (σ.symm j), fun i => ?_, fun j => hπ_star.2.2 (σ.symm j)⟩
      calc ∑ j, antitonicCoupling T i (σ.symm j)
          = ∑ k, antitonicCoupling T i k := Fintype.sum_equiv σ.symm _ _ (fun _ => rfl)
        _ = u i := hπ_star.2.1 i
    refine ⟨π, hπ, ?_⟩
    have hval : ∑ i, ∑ j, π i j * g i * dot w (x j) =
        (1 / ((T + 1 : ℕ) : ℝ)) * (∑ k : Fin (T + 1), g k.rev * dot w (x (σ k))) := by
      have hpull : ∑ i, ∑ j, π i j * g i * dot w (x j) =
          ∑ i, ∑ k, antitonicCoupling T i k * g i * dot w (x (σ k)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        exact (Fintype.sum_equiv σ _ _ (fun k => by simp [π])).symm
      rw [hpull]
      have hinner : ∀ i : Fin (T + 1),
          ∑ k : Fin (T + 1), antitonicCoupling T i k * g i * dot w (x (σ k)) =
          (1 / ((T + 1 : ℕ) : ℝ)) * (g i * dot w (x (σ i.rev))) := by
        intro i
        unfold antitonicCoupling
        simp [mul_assoc]
      simp_rw [hinner, ← Finset.mul_sum]
      congr 1
      exact Fintype.sum_equiv Fin.revPerm _ _ (fun i => by simp [Fin.revPerm])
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
#print axioms Nicolai2026.sum_by_parts
#print axioms Nicolai2026.discrete_hoeffding_identity
#print axioms Nicolai2026.countermonotonic_lower_bound
#print axioms Nicolai2026.antitonicCoupling_mem
#print axioms Nicolai2026.empirical_rearrangement_min
#print axioms Nicolai2026.sharp_distributional_bound_quantile
#print axioms Nicolai2026.sharp_distributional_bound
#print axioms Nicolai2026.lower_implies_upper
#print axioms Nicolai2026.positivity_threshold
#print axioms Nicolai2026.spectral_risk_convex
