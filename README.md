# Heavy-tailed spatial fluctuations for the parabolic Anderson model

Lean 4 companion to *Heavy-tailed spatial fluctuations for the parabolic Anderson model with α-stable Lévy noise* by **Juan J. Jiménez and Barkat Mian**.

The manuscript is in preparation for arXiv. Appendix B describes the formal model and the scope of each verification.

## Main results

Let $d\ge1$, $1<\alpha<\min(2,1+2/d)$, and $t>0$. The parabolic Anderson model starts from $u(0,x)=1$ and is driven by centered, totally right-skewed $\alpha$-stable space-time Lévy noise. Write $u^{(\beta)}$ for the solution at coupling $\beta$, and set

$$
u_R(t)=\frac{1}{\beta_RR^{d/\alpha}}
\int_{[-R,R]^d}\big(u^{(\beta_R)}(t,x)-1\big)\,\mathrm dx,
\qquad
Z_t=\xi^{(\alpha)}((0,t)\times[-1,1]^d).
$$

**Theorem 1.1.** For deterministic $\beta_R>0$ bounded for sufficiently large $R$, $u_R(t)$ converges in distribution to $Z_t$ as $R\to\infty$ if and only if $\lambda_R=\beta_R^\alpha\log R\to0$. The Lean theorem uses real radii and realizes $Z_t$ as the compensated noise integral on the same probability space. In the convergence regime, $d_W(u_R(t),Z_t)\le C(\lambda_R+R^{-1})$ for all sufficiently large $R$. [Criterion](StablePAM/Main/ManuscriptMain.lean#L11) · [Eventual upper bound](StablePAM/Main/WindowWeakConvergence.lean#L39)

**Theorem 1.2.** For sufficiently large $R$, $0<\beta\le1$, and $\lambda_R=\beta^\alpha\log R$ below a fixed small threshold, the Wasserstein-1 distance is bounded below by $c\lambda_R-CR^{-1/2}$ and above by $C(\lambda_R+R^{-1})$. The same target works for all admissible $R$ and $\beta$. Along a sequence with $\lambda_R\to0$ and $R^{-1/2}=o(\lambda_R)$, the two bounds give the exact order $\lambda_R$. [Two-sided bounds](StablePAM/Main/WassersteinTheorem.lean#L33) · [Exact order](StablePAM/Main/WindowWeakConvergence.lean#L76)

**Corollary 1.3.** Under $\beta_R^\alpha\log R\to0$, the averages over dilated axis-aligned boxes converge jointly at finitely many nonnegative times. This includes overlapping and repeated boxes. The limiting process for a box $B$ has a càdlàg version and Lévy measure $|B|\nu_\alpha$. The processes for boxes with pairwise null intersections are independent. [Joint convergence](StablePAM/Main/RectangleFiniteDimensional.lean) · [Lévy processes and increment exponent](StablePAM/Main/RectangleLevyProcess.lean) · [Independence](StablePAM/Noise/StableNoiseIndependence.lean)

**Corollary 1.4.** For $1<q<\alpha$, put $\kappa=d(1-1/q)$. The first-mean error of the uncentered spatial average $(2R)^{-d}\int_{[-R,R]^d}u^{(\beta)}(t,x)\,\mathrm dx$ is bounded by $CR^{-\kappa}(\log R)^{\kappa/2}$ for $R\ge e$, uniformly in $0<\beta\le1$. For each fixed coupling in this range, the average tends to one almost surely and in $L^1$ along real radii. [First-mean rate](StablePAM/Corollaries/SpatialMeanRate.lean) · [Law of large numbers](StablePAM/Main/SpatialLawOfLargeNumbers.lean)

### The additive heat equation

Section 1.1 introduces the zero-initial-data additive field through its mild equation (1.5). At each fixed $t>0$, Lean constructs a version of $v(t,x)=\beta\int_0^t\int\rho_{t-s}(x-y)\,\xi^{(\alpha)}(\mathrm ds,\mathrm dy)$ jointly measurable in position and the noise. Spatial integration over the cube commutes with the compensated integral. The proof first interchanges the integrals at positive lower mark cutoff and then uses translation invariance to pass to the limit in $L^1$. For every fixed $\beta>0$, Lean proves

$$
\frac{1}{\beta R^{d/\alpha}}\int_{[-R,R]^d}v(t,x)\,\mathrm dx
\xrightarrow{\mathrm d}Z_t \qquad (R\to\infty).
$$

The limit holds for any jointly measurable version of the fixed-time convolution in the library's integral convention. The normalization cancels the fixed factor $\beta$. [Additive theorem](Additive.lean#L13) · [Arbitrary jointly measurable versions](StablePAM/Main/AdditiveSpatialLimit.lean#L16) · [Stochastic Fubini identity](StablePAM/Windows/AdditiveHeat.lean#L317)

## From the manuscript to the Lean files

| Manuscript | Formal development |
| --- | --- |
| **Section 2**, preliminaries | The cutoff series, their mild equations and the point-to-point partition function. Theorem 2.4 has an $L^1$ cutoff limit, nonnegativity, mean one, spatial stationarity and moment bounds in the formal model. The mild equation uses the companion's compensated cutoff integral. [Cutoff model](StablePAM/Solution/Model.lean) · [Mild equation](StablePAM/Solution/PoissonMildIntegral.lean) · [Uniform moments](StablePAM/Moments/GeneralMoment.lean#L393) |
| **Section 2**, large marks and Proposition 2.6 | The positive expansion is proved in recursive form, including an infinite upper cutoff, and the signed expansion is summable in $L^1$. For finite upper cutoffs, the all-orders moment estimates retain the Gamma denominator and give $L^\alpha$ summability. [Positive expansion and means](StablePAM/LargeMarks/PositiveMarkSeries.lean) · [Signed expansion](StablePAM/LargeMarks/CompensatedMarkExpansion.lean) · [All-orders summability](StablePAM/LargeMarks/LargeOrderSeries.lean#L87) |
| **Section 3**, sufficiency | The cutoff spatial Fubini identity, the nonlinear remainder, and the same-noise comparison after removing the cutoffs. Theorem 3.5 gives quantitative sufficiency. [Cutoff Fubini](StablePAM/Windows/WindowFubini.lean) · [Remainder](StablePAM/Windows/NonlinearWindowRemainder.lean) · [Quantitative sufficiency](StablePAM/Windows/QuantitativeSufficiency.lean) |
| **Section 4**, Wasserstein estimates | Stable smoothing at the heat-window clock, the cutoff comparison identity (4.9), and the transport estimates. The jump formula is proved for the cutoff martingale $M$. [Lemma 4.1](StablePAM/Comparison/StableSmoothing.lean#L73) · [Stable generator identity](StablePAM/Noise/StandardStableLaw.lean#L64) · [Comparison identity](StablePAM/Comparison/ComparisonStableMaster.lean) · [Transport rates](StablePAM/Comparison/ComparisonTransportRates.lean) |
| **Equations (4.17)–(4.19)**, Poisson add-one formulas | Equation (4.17) splits the cutoff field at the inserted atom. Equation (4.18) gives the mass increment and (4.19) its mean. At a fixed deterministic $s$, for intensity-almost every inserted point $(r,w,z)$ with $0<r<s$ and $z\in(a,b]$, the increment of $M_s$ is almost surely nonnegative and equals $R^{-d/\alpha}z\,u_I(r,w)\mathcal H_s(r,w)$. Its expectation is $R^{-d/\alpha}z\,\Phi_R(r,w)$, at most $R^{-d/\alpha}z$. [Cutoff-field insertion](StablePAM/Blocks/InsertedMass.lean#L19) · [Increment and mean](StablePAM/Comparison/RetainedCutoffM.lean#L122) · [Mean of the Green window](StablePAM/Blocks/InsertedMass.lean#L231) |
| **Section 5**, necessity | Proposition 5.1 uses independent spatial blocks and a two-atom lower bound to exclude weak convergence along the unbounded-coupling-budget sequence. Proposition 5.12 treats bounded budgets through lower moment bounds and uniform integrability. [Independent blocks](StablePAM/Blocks/SpatialSplicedBlocks.lean) · [Two-atom estimates](StablePAM/Blocks/SpatialQualifiedPairs.lean) · [Bounded-budget argument](StablePAM/Blocks/BoundedBudgetNecessity.lean) |
| **Section 6**, corollaries | The boxwise comparison and common noise give finite-dimensional limits. Gaussian localization and thin-set estimates enter the spatial law of large numbers. [Finite-dimensional theorem](StablePAM/Main/RectangleFiniteDimensional.lean) · [Spatial strong law](StablePAM/Corollaries/SpatialStrongLaw.lean) |
| **Appendix A**, auxiliary estimates | The compensated $L^1$ bound (A.1), the exact $L^2$ isometry (A.2), and the final $L^p$ bound of (A.3) for $1<p<2$. These estimates take jointly measurable configuration-predictable integrands. A general marked integrand from the usually augmented filtration needs a configuration representation. The latter two estimates use completion from bounded finite-intensity integrands and need only their respective moment assumptions. The signed-amplitude estimates, heat boundary layer, and von Bahr–Esseen inequality are also formalized. [First-moment estimate](StablePAM/Solution/Compensated.lean#L175) · [Moment completion](StablePAM/Noise/CompensatedCompletion.lean) · [Boundary layer](StablePAM/Windows/HeatLayer.lean#L214) · [Independent sums](StablePAM/Auxiliary/IndependentSums.lean) |

## Scope of verification

- **Noise and predictability.** The project constructs a Poisson random measure satisfying the Mecke identity at the stable intensity. An externally supplied noise is represented by an s-finite kernel satisfying that identity. In the companion, a configuration-predictable integrand is jointly measurable and is unchanged when an atom at its current time or later is inserted. The bridge from an external noise given only by independent Poisson counts remains open. [Poisson construction](PoissonRM/SigmaFinite.lean#L142) · [Stable intensity and noise](StablePAM/Solution/Model.lean) · [Predictability](StablePAM/Solution/Compensated.lean#L91)
- **Stochastic integrals and point-to-point kernels.** The mild solutions use the project's compensated Poisson cutoff construction. Identifying it with the literature's stochastic integral conventions remains open. The project defines $\mathcal Z_I$ by the point-to-point series (2.11) and proves its mild equation, composition and propagation. Identification with an independently constructed mild solution requires a uniqueness result. [Mild integral](StablePAM/Solution/PoissonMildIntegral.lean) · [Point-to-point identities](StablePAM/Solution/KernelIdentities.lean)
- **Quantitative estimates.** The stochastic boundary estimate of Lemma 3.3 uses a larger constant inside the power and has the manuscript's decay exponent. The deterministic heat boundary estimate of Lemma A.3 has the manuscript's constant, including the factor $2/3$. For (A.3), the completed integral satisfies the final $L^p$ estimate with an explicit constant. The intermediate Burkholder–Davis–Gundy inequality remains open. [Stochastic boundary](StablePAM/Windows/SameNoiseBoundary.lean) · [Deterministic boundary](StablePAM/Windows/HeatLayer.lean#L214) · [Completed moment estimate](StablePAM/Noise/CompensatedCompletion.lean#L335)
- **Proofs adapted to the formal tools.** Section 4 uses the stable jump integral operator and proves the comparison formula for the cutoff martingale. The separate Itô formula for the stable process in the manuscript remains outside the formalization. Section 5 uses a Gaussian heat barrier for localization. The killed-field survival identity of Lemma 5.2 and the exact Brownian exit-probability form in Lemma 5.3 remain open. In Lemma 5.3(ii) the Lean projection conditions on the spatial restriction over all times and uses a common interior distance. [Cutoff jump formula](StablePAM/Comparison/ComparisonItoFormula.lean) · [Gaussian barrier](StablePAM/Blocks/SpatialExitBarrier.lean)

## Build and verify

Install Elan and run the following commands from the repository root. The project pins **Lean 4.36.0** and Mathlib commit **fc4f59e**.

~~~sh
lake exe cache get
sh scripts/check.sh
~~~

The script builds the libraries, scans project declarations for axioms, and checks the statements of the main results against the manuscript notation. The axiom scan permits the standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound`. Additional checks exercise coupling regimes, joint box-and-time limits, all real radii in the spatial strong law, and a compensated integrand with infinite first-moment integral. [Dependency manifest](lake-manifest.json) · [Checks](scripts/checks/) · [Axiom scan](scripts/AxiomScan.lean)

~~~sh
lake build Additive
lake build PoissonRM
~~~

Use `import Additive` for the introductory limit, `import PoissonRM` for the Poisson random measure library, or `import StablePAM` for the full library. The proof guide follows the manuscript's sections, the declaration ledger lists the main results, and the coverage file records the required noise interface. [Proof guide](docs/ProofGuide.md) · [Declaration ledger](claims.yaml) · [Coverage file](coverage.yaml)

A separate comparator pilot checks the finite-intensity Poisson Laplace functional. The two proof libraries and the comparator solution build independently of the challenge statement. [Challenge](Challenge.lean) · [Solution](Solution.lean) · [Comparator configuration](comparator.json)

To run the comparator on Linux with working bubblewrap and the pinned toolchain:

~~~sh
export PATH="$(lean --print-prefix)/bin:$PATH"
lake comparator --config comparator.json
~~~

## Acknowledgments

We thank Le Chen ([chenle02](https://github.com/chenle02)) for his help with Lean and for suggesting [lean-pkg](https://github.com/lean-pkg/lean-pkg).

## Review and citation

AI tools assisted with the formalization and multiple rounds of adversarial review of its correspondence with the manuscript. Lean’s kernel checks the proofs.

Juan J. Jiménez and Barkat Mian, *Heavy-tailed spatial fluctuations for the parabolic Anderson model with α-stable Lévy noise*. The arXiv identifier and public release tag are pending.
