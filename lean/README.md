# Lean 4 Formalization: The Shape of the Pricing Kernel

Standalone Lean 4 (`v4.32.2`) + Mathlib formalization of the theoretical results in Francesco Nicolai (2026), *The Shape of the Pricing Kernel*.

All **37 Lean theorems** across five modules compile with `-DwarningAsError=true`, zero `sorry`, and only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). See [verification.txt](verification.txt) for file hashes and per-theorem axiom checks, and [claims.csv](claims.csv) for the claim-by-claim ledger.

## Formalized Modules

| File | Coverage | Theorems |
| --- | --- | --- |
| [DistributionalBound.lean](ShapeOfPricingKernel/DistributionalBound.lean) | Theorem 1 (finite-state necessity and sufficiency via compactness and convexity of the transport polytope and Hahn-Banach separation), discrete Frechet-Hoeffding lower bound, Remark 1 symmetry, Remark 3 positivity threshold and spectral-risk convexity | 12 |
| [HJBound.lean](ShapeOfPricingKernel/HJBound.lean) | Classic and shape-adjusted HJ bounds, countermonotonic lognormal correlation formula (Eq. 4), equal-volatility `-exp(-sigma^2)` simplification, strict `> -1` obstruction, and bounded-downside `O(sqrt(p))` ceiling | 8 |
| [TwoState.lean](ShapeOfPricingKernel/TwoState.lean) | Two-state Gaussian correlation ceiling (Eq. 3), `p = 1/2` specialization `sqrt(2/pi)`, and an explicit two-point separation witness clearing nonnegative HJ while failing the distributional bound | 7 |
| [EntropyAndShape.lean](ShapeOfPricingKernel/EntropyAndShape.lean) | BCZ relative entropy bound (Eq. 9), exact peso rescue crash formula (Eq. 10), convexity of `G_adm`, unbounded skewness under independent mean-one multiplicative noise at fixed variance, and upper superquantile vs naive conditional expectation under atoms | 6 |
| [CompleteMarkets.lean](ShapeOfPricingKernel/CompleteMarkets.lean) | Sharpness boundary: payoff-expansion monotonicity, complete-market uniqueness of `E[m \| x]`, Strassen convex-order necessity (`m* <=_cx G`), and a 3-state U-shaped kernel witness | 4 |

## Sharpness of Theorem 1 and the Complete-Market (Strassen) Limit

### Why Theorem 1 is sharp given `(G, F_x, q)`

Given only the candidate marginal SDF distribution `G`, the physical joint distribution `F_x` of a traded payoff vector `x` in `R^N`, and the observed price vector `q` in `R^N`, Theorem 1 is mathematically unimprovable. Because Theorem 1 is an exact necessary and sufficient condition (`sharp_distributional_bound`), any candidate `G` that satisfies Eq. (5) for all portfolios `w` admits an actual joint probability distribution `pi` with exact marginals `(G, F_x)` that prices every asset in `x` (`E_pi[m x] = q`). No bound using only `(G, F_x, q)` can reject a candidate `G` that passes Theorem 1. Every moment or entropy bound on the same traded asset vector `x` (Hansen-Jagannathan, nonnegative HJ, Snow moment bounds, and Alvarez-Jermann / Backus-Chernov-Zin entropy bounds) is strictly implied by Theorem 1.

### Adding nonlinear payoffs (options) and the complete-market limit

Theorem 1 tests the linear span of `x` (`w'x`). Tightening the bound further requires adding information outside `(G, F_x, q)`, most importantly pricing **nonlinear payoffs `f(x)`** such as index options (which pin down the risk-neutral distribution, as in Martin 2017 and Martin and Shi):

1. **Monotonic shrinkage (`payoff_expansion_shrinks_couplings`)**: Enlarging the priced payoff vector `x` to include nonlinear payoffs `f(x)` shrinks the set of admissible pricing couplings `P_price(G, F_x, q)` monotonically, which tightens the admissibility restriction on `G`.
2. **Complete-market uniqueness (`projected_sdf_unique`)**: In the complete-market limit where all measurable functions of `x` are priced (on a finite state space, all state indicators `1_{x = j}`), the state-conditional expectation `m*(x) = E[m | x]` (the projected SDF) is pinned down uniquely.
3. **Strassen's convex-order condition (`complete_market_convex_order`)**: Once `m* = E[m | x]` is pinned down, Jensen's inequality implies that for every convex test function `phi : R -> R`,
   ```text
   E[phi(m*(x))] <= E_G[phi(m)].
   ```
   Thus `G` must dominate the projected SDF `m*` in convex order (`m* <=_cx G`, meaning `G` is a mean-preserving spread of `m*`). By Strassen's theorem, this convex-order condition is also sufficient for existence of a coupling with conditional expectation `m*`.
4. **Strict gap between linear-span Theorem 1 and complete markets (`nonlinear_strictly_tighter_witness`)**: On three equiprobable states `x = (-1, 0, 1)` with a U-shaped projected SDF `m* = (3/2, 0, 3/2)` (mean `1`, pricing `x` at `0` and `x^2` at `1`), a flat candidate SDF `G = 1` passes Theorem 1 for the linear span `(1, x)` yet misprices the nonlinear payoff `x^2` (`2/3 < 1`) and violates Strassen's convex-order test (`E[G^2] = 1 < 3/2 = E[(m*)^2]`).

## Build and Verify

```powershell
lake exe cache get
lake build
```
