# Formal Proofs for *The Shape of the Pricing Kernel*

This folder contains machine-checked proofs in Lean 4 of the results in *The Shape of the Pricing Kernel*. There are 37 lean steps that are all compiled without warnings ad zero unproved steps (see [verification.txt](verification.txt) for the full log and [claims.csv](claims.csv) for the claim-by-claim mapping to the paper).

## Is Theorem 1 the Best Possible Bound?

Yes, given the space of payoffs! Fix a candidate SDF distribution $G$, the physical distribution $F_x$ of traded payoffs $x$, and their prices $q$. Theorem 1 is an iff condition. Therefore, when a distribution $G$ satisfies the bound across all *linear* portfolios $w'x$, then there exists a valid joint probability distribution of $(m, x)$ with marginal distributions $G$ and $F_x$ that prices every asset in $x$, i.e., $\mathbb{E}[m x] = q$. The next step is to realise that, since the pricing distribution exists, no stronger inequality that relies only on knowning $G$, $F_x$ and $q$ can reject $G$. Therefore, every inequality that relies on bounds built from moments of the distribution (e.g., Hansen-Jagannathan, Snow moment bounds,  Backus-Chernov-Zin entropy etc) is implied by Theorem 1. So in this sense this is the "best" possible bound.

## What Happens When Options Are Added?

I have played around with this for a while. If the previous argument generalises Hansen-Jagannathan or the entropy bounds, this part generalises Martin & Shi (2026). It turns out that if we have prices of a complete set of options we can do even better. The key is to have the price of all the digital options from which we can construct conditional projections of the SDF on this asset. For instance, if we have a full set of digital option prices on the S&P500 we can obtain much better information about the projection of the SDF on the market. In Theorem 1 we use only the information on the linear span of traded payofs! Here we use nonlinear payoffs!

With the option prices, we can restrict the set of admissible joint distributions since any SDF must also price both the underlying assets $x$ and all the derivatives. As the number of possible payoffs grows, the set of plausible distributions obviously shrinks therefore the bounds on $G$ become tighter.

If markets are complete, as I was mentioning above, we can obtain the full $\mathbb{Q}$ distribution from butterflies or digitals. In my experience working with this data in the past few weeks digitals are better behaved. But do not trust me on this. Then we can pin down the projection of the SDF, which I usually call $m^*(x) = \mathbb{E}[m \mid x]$. When $m^*(x)$ is fixed the true SDF $m$ can different from it only by idiosyncratic noise, or at least noise that is orthogonal to the space of traded payoffs. That means that when we add the noise, the distribution of the true SDF is a mean-preserving spread of the conditional one. We then use Jensen's inequality and Strassen's theorem (whose existence I learnt about two weeks ago) to show that for every function $\varphi$,

$$\mathbb{E}[\varphi(m^*(x))] \le \mathbb{E}_G[\varphi(m)].$$

What does this mean? A candidate marginal SDF distribution $G$ can price a complete set of options on $x$ if and only if $G$ is a mean-preserving spread of the projected pricing kernel $\mathbb{E}[m \mid x]$. Notice that this is an IFF condition. One direction is obvious, the other less so to me but apparently is a consequence of Strassen's theorem. I never got around writing this down but I have a series of conversations on this.

This argument has three parts: 1-monotonic shrinkage from adding nonlinear payoffs, 2-uniqueness of the projected SDF in complete markets, 3-necessity of the convex-order condition (Strassen). We prove them formally in [CompleteMarkets.lean](ShapeOfPricingKernel/CompleteMarkets.lean).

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
