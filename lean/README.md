# Formal Proofs for *The Shape of the Pricing Kernel*

This folder contains machine-checked proofs in Lean 4 of the theoretical results in Francesco Nicolai (2026), *The Shape of the Pricing Kernel*. Lean checks every logical step from first principles, confirming that the theorems, correlation ceilings, and counterexamples in the paper hold without hidden assumptions or algebraic slips. All 37 theorems across five files compile with zero warnings and zero unproved placeholders (see [verification.txt](verification.txt) for the full log and [claims.csv](claims.csv) for the claim-by-claim mapping to the paper).

## Is Theorem 1 the Best Possible Bound?

Given only a candidate marginal SDF distribution $G$, the physical joint distribution $F_x$ of a vector of traded payoffs $x$, and their prices $q$, **yes**. Theorem 1 is an exact necessary and sufficient condition. Whenever a candidate distribution $G$ satisfies the distributional bound across all linear portfolios $w'x$, there exists a valid joint probability distribution of $(m, x)$ with exact marginals $G$ and $F_x$ that prices every asset in $x$ exactly ($\mathbb{E}[m x] = q$). Because an actual pricing distribution exists, no stronger inequality that relies only on $(G, F_x, q)$ can reject $G$. Every moment or entropy bound built from the same traded asset vector $x$ (Hansen-Jagannathan, nonnegative Hansen-Jagannathan, Snow moment bounds, and Backus-Chernov-Zin entropy) is therefore strictly implied by Theorem 1.

## What Changes When Options Are Added?

Theorem 1 tests the linear span of the traded payoffs $x$, meaning all static portfolios $w'x$. Tightening the bound further requires additional market information beyond $(G, F_x, q)$, most naturally the prices of nonlinear payoffs $f(x)$ such as index options.

Adding option prices restricts the set of admissible joint distributions of $(m, x)$ because any valid pricing kernel must now price both the underlying assets and the options. As the set of priced payoffs grows, the set of feasible joint distributions shrinks monotonically, and the resulting test on $G$ becomes strictly tighter.

In the complete-market limit where options at every strike on $x$ are traded, option prices pin down the risk-neutral distribution of $x$ (as in Martin 2017 and Martin and Shi) and therefore pin down the projected pricing kernel $m^*(x) = \mathbb{E}[m \mid x]$ uniquely in every state of $x$. Once the conditional expectation $m^*(x)$ is fixed, the true SDF $m$ can differ from $m^*(x)$ only by noise that has zero conditional mean given $x$. Adding mean-zero noise can only spread out the distribution of the SDF. By Jensen's inequality and Strassen's theorem, the sharp condition on the marginal distribution $G$ in complete markets is convex order: for every convex function $\varphi$,

$$\mathbb{E}[\varphi(m^*(x))] \le \mathbb{E}_G[\varphi(m)].$$

In economic terms, a candidate marginal SDF distribution $G$ can price a complete set of options on $x$ if and only if $G$ is a mean-preserving spread of the projected pricing kernel $\mathbb{E}[m \mid x]$.

A simple three-state example illustrates the gap between linear portfolios and options. Suppose an asset payoff $x$ takes the values $-1$, $0$, and $+1$ with equal probability $1/3$, and the true projected pricing kernel is U-shaped, taking values $(3/2, 0, 3/2)$ across those three states. Because the U-shape is symmetric, the expected pricing product $\mathbb{E}[m^* x]$ equals zero, so the asset has zero excess return. A completely flat, risk-neutral candidate SDF ($m \equiv 1$) prices both the risk-free bond at $1$ and the underlying asset at $0$, so it passes Theorem 1 on linear portfolios of $(1, x)$. Once we add a single nonlinear payoff $x^2$ (a symmetric option payoff), the true price is $1$, whereas the flat candidate prices $x^2$ at $2/3$. The flat candidate fails because a constant cannot be a mean-preserving spread of $(3/2, 0, 3/2)$, reflected in $\mathbb{E}[(m^*)^2] = 3/2 > 1 = \mathbb{E}[1^2]$.

All four parts of this argument (monotonic shrinkage from adding nonlinear payoffs, uniqueness of the projected SDF in complete markets, necessity of the convex-order condition, and the three-state U-shaped pricing kernel example) are formally proved in [CompleteMarkets.lean](ShapeOfPricingKernel/CompleteMarkets.lean).

## Summary of Formalized Results

| Paper Section | Economic Results Proved | Lean File |
| --- | --- | --- |
| Sections 1-2 | Classic and shape-adjusted Hansen-Jagannathan bounds; countermonotonic lognormal correlation ceiling (Eq. 4), equal-volatility formula $-e^{-\sigma^2}$, and proof that lognormals never attain correlation $-1$; $O(\sqrt{p})$ rare-disaster ceiling for bounded-downside returns | [HJBound.lean](ShapeOfPricingKernel/HJBound.lean) |
| Section 2 & 4 | Two-state Gaussian correlation ceiling (Eq. 3) and its $\sqrt{2/\pi}$ value at $p = 1/2$; explicit two-point SDF that clears nonnegative Hansen-Jagannathan while failing the distributional bound | [TwoState.lean](ShapeOfPricingKernel/TwoState.lean) |
| Section 3 | Theorem 1 (necessity and sufficiency on finite-support distributions via compactness, convexity, and Hahn-Banach separation), discrete Frechet-Hoeffding lower bound, lower-to-upper bound symmetry (Remark 1), positivity threshold for rescaling, and convexity of the spectral risk program (Remark 3) | [DistributionalBound.lean](ShapeOfPricingKernel/DistributionalBound.lean) |
| Sections 4-5 | Backus-Chernov-Zin relative entropy bound (Eq. 9); exact missing-crash rescue formula (Eq. 10); convexity of the admissible quantile set; unbounded skewness under independent mean-one noise at fixed variance; upper superquantile versus naive conditional expectation under atoms | [EntropyAndShape.lean](ShapeOfPricingKernel/EntropyAndShape.lean) |
| Sharpness & Options | Monotonic shrinkage from adding nonlinear payoffs, uniqueness of the projected SDF $\mathbb{E}[m \mid x]$ in complete markets, Strassen convex-order necessity, and the three-state U-shaped kernel example | [CompleteMarkets.lean](ShapeOfPricingKernel/CompleteMarkets.lean) |

## Reproducing the Proofs

To check all proofs locally with Lean 4 (`v4.32.2`), run the following commands inside this `lean/` directory:

```bash
lake exe cache get
lake build
```
