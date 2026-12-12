# Guide to the formalization

For the statement of Theorem 1.1, start with `StablePAM.SectionFour.spatial_average_stable_iff`. Its left-hand side is the centered spatial integral written in manuscript notation. Its target is the compensated noise on the unit cube, realized on the same probability space. The necessity proof treats both bounded and diverging values of $\beta_R^\alpha\log R$. [Main statement](../StablePAM/Main/ManuscriptMain.lean) · [Necessity and sufficiency](../StablePAM/Main/SpatialCriticalEquivalence.lean)

## Poisson random measures

The package can be used independently of the spatial model via `import PoissonRM`. The declarations are in the `ProbabilityTheory` namespace.

| Construction | Lean source |
| --- | --- |
| Finite-intensity law, its Laplace functional, Poisson counts and independence on disjoint sets | [FiniteIntensity](../PoissonRM/FiniteIntensity.lean) |
| Mecke identity and its proof for a finite random configuration | [Mecke](../PoissonRM/Mecke.lean) · [FiniteConfig](../PoissonRM/FiniteConfig.lean) |
| Construction for s-finite intensity from independent finite configurations | [Infinite product](../PoissonRM/InfinitePi.lean) · [Existence](../PoissonRM/SigmaFinite.lean) · [Superposition](../PoissonRM/Superposition.lean) |
| Determination of the law for σ-finite intensity, transport and independent splitting | [Uniqueness](../PoissonRM/Uniqueness.lean) · [Transport](../PoissonRM/Transport.lean) · [Independent splitting](../PoissonRM/IndependentSplit.lean) |

`ProbabilityTheory.exists_satisfiesMecke` constructs a probability space and a noise satisfying the project’s Mecke identity. `StablePAM.exists_poisson` specializes it to the manuscript’s intensity. Applying theorems to a separately supplied random measure requires evidence for `SatisfiesMecke` and an s-finite kernel. Deriving this particular test-function interface from independent Poisson counts alone remains open. [Formal hypothesis](../PoissonRM/Mecke.lean) · [Stable noise model](../StablePAM/Solution/Model.lean)

## Following the proof through the manuscript

| Part | Where to start | Proof components |
| --- | --- | --- |
| Section 2. Cutoff construction and the mild equation | [Cutoff model](../StablePAM/Solution/Model.lean) · [Mild integral](../StablePAM/Solution/PoissonMildIntegral.lean) | Predictability and the cutoff limit; local moment bounds at two exponents; kernels with a point source. [Solution](../StablePAM/Solution/) · [Moments](../StablePAM/Moments/) |
| Section 2. Expansion in the large marks | [Compensated expansion](../StablePAM/LargeMarks/CompensatedMarkExpansion.lean) · [All-orders estimate](../StablePAM/LargeMarks/LargeOrderMoment.lean) · [Summability](../StablePAM/LargeMarks/LargeOrderSeries.lean) | At each finite upper cutoff, the signed coefficients satisfy the critical Gamma bound at every order and sum to the cutoff solution in $L^\alpha$. [Large marks](../StablePAM/LargeMarks/) |
| Section 3. Approximation of spatial averages | [Cutoff Fubini](../StablePAM/Windows/WindowFubini.lean) · [Same-noise approximation](../StablePAM/Windows/QuantitativeSufficiency.lean) | The average is compared in first mean with the compensated noise on the growing cube. [Windows](../StablePAM/Windows/) |
| Section 4. Wasserstein estimates | [Stable law](../StablePAM/Noise/StandardStableLaw.lean) · [Comparison identity](../StablePAM/Comparison/ComparisonStableMaster.lean) · [Transport estimates](../StablePAM/Comparison/ComparisonTransportRates.lean) | Stable semigroup, cutoff martingale, generator estimates and passage to the full field. [Stable noise](../StablePAM/Noise/) · [Comparison](../StablePAM/Comparison/) |
| Section 5. Necessity | [Bounded budgets](../StablePAM/Blocks/BoundedBudgetNecessity.lean) · [Spliced blocks](../StablePAM/Blocks/SpatialSplicedBlocks.lean) · [Critical equivalence](../StablePAM/Main/SpatialCriticalEquivalence.lean) | Localization, two-atom lower bounds and independent-block estimates. [Blocks](../StablePAM/Blocks/) |
| Section 6. Corollaries | [Joint convergence](../StablePAM/Main/RectangleFiniteDimensional.lean) · [Real-radius strong law](../StablePAM/Corollaries/SpatialStrongLaw.lean) | Rectangular windows, stable increments, the spatial mean and its quantitative rate. [Corollaries](../StablePAM/Corollaries/) |
| Appendix A | [Signed amplitudes](../StablePAM/Auxiliary/SignedAmplitude.lean) · [Amplitude moments](../StablePAM/Auxiliary/SignedAmplitudeMoment.lean) · [Heat boundary layer](../StablePAM/Windows/HeatLayer.lean) · [Independent sums](../StablePAM/Auxiliary/IndependentSums.lean) | Auxiliary integration and moment inequalities. |

### Compensated moments in Appendix A

Equation (A.2) is proved for every measurable configuration-predictable integrand with $\mathbb E\int |G|^2\,d\mu<\infty$. For $1<p<2$, the final bound in (A.3) assumes only $\mathbb E\int |G|^p\,d\mu<\infty$. The estimates apply directly to marked functions of the configuration that are invariant under insertion at the present or a future time. Moving from an arbitrary marked integrand predictable for the usually augmented filtration requires a representation step. Both estimates use the same bounded finite-intensity approximations. The limits agree almost surely across exponents and agree with the pathwise compensated integral when $\mathbb E\int |G|\,d\mu<\infty$. The intermediate Burkholder–Davis–Gundy inequality in (A.3) remains open. [Construction and expectation formulas](../StablePAM/Noise/CompensatedCompletion.lean)

A separate check uses $G(s)=1/s$ on $(1,\infty)$ with Lebesgue time intensity. Its first moment integral diverges, yet the $L^2$ and $L^p$ constructions for $1<p<2$ give the same random variable almost surely. [Infinite-first-moment example](../scripts/checks/CompensatedMoments.lean)

## Scope of the comparison with the paper

- **Mild solution.** At each fixed endpoint, the predictable solution satisfies the mild equation with the integral defined as the probability limit of compensated Poisson cutoffs. Identification with a separately constructed Itô–Walsh integral remains open. [Poisson mild integral](../StablePAM/Solution/PoissonMildIntegral.lean)
- **Brownian localization.** The block proof uses a Gaussian error bound obtained from a heat-kernel barrier. For the projection estimate the formal conditioning includes all times in the spatial region and uses a common interior distance. The exact killed-field survival identity in Lemma 5.2 and the Brownian exit-probability form of Lemma 5.3 remain open. [Barrier](../StablePAM/Blocks/SpatialExitBarrier.lean) · [Resampling](../StablePAM/Blocks/SpatialNoiseLocality.lean) · [Conditional expectation](../StablePAM/Blocks/SpatialProjection.lean)
- **Limiting processes.** Corollary 1.3 gives finite-dimensional convergence. The limiting box process has a càdlàg modification, and its increment exponent identifies the Lévy measure. The formal independence hypothesis permits boxes that touch on a boundary of Lebesgue measure zero. [Lévy process](../StablePAM/Main/RectangleLevyProcess.lean) · [Process independence](../StablePAM/Noise/StableNoiseIndependence.lean)

## Checks of the public statements

The manuscript-form checks instantiate the proved declarations with the spatial integral, the common noise and the order of quantifiers visible in their statements. They can be run with the command in the [README](../README.md).

- [Main theorem](../scripts/checks/MainTheorem.lean) checks the uniform Wasserstein constant and the choice of a single target before the coupling varies. [Coupling regimes](../scripts/checks/CouplingRegimes.lean) exercises budgets tending to zero, staying at one and diverging.
- [Corollaries](../scripts/checks/Corollaries.lean) checks repeated box selections and the supremum of the expected errors over couplings. [Spatial mean](../scripts/checks/SpatialMean.lean) checks the real-radius quantifiers, one concrete decay exponent and the exact mean.
