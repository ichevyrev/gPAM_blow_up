# Guide to the Lean proof

[Paper](finite-time-blow-up.pdf) · [Project overview](../README.md) · [Verification commands](../README.md#verify-the-formalisation) · [Proof map](#proof-map) · [Fidelity audit](../FIDELITY_AUDIT.md)

[GPAM.exists_gpam_blowup_global](../GPAM.lean#L49) proves [Theorem 1.1](../counterexample.tex#L77) for a fixed smooth remainder of the heat kernel. [GPAM.exists_gpam_blowup_localised](../GPAM.lean#L143) constructs the localised kernel and discharges the kernel hypotheses.

The state is $\mathbb C$ with real derivatives. Space is the real cover of the circle with period $2\pi$. The models live on the whole time axis. The maximal solution lives on $[0,T_\ast)$, with weighted bounds on each $[0,S]$ for $S\lt T_\ast$. The reconstruction satisfies

$$
  u(t,x)=\exp((T_\ast-t)^{-1})\,e^{ix}+O(1)
$$

uniformly in space. For every $\varepsilon>0$ the [driver](../GPAM/SpatialDriver.lean#L52) belongs to $L^\infty_t\mathcal C^{-1-\varepsilon}_x$ and has parabolic order $-1-\varepsilon$. It has compact time support, is smooth before $T_\ast$ and vanishes at and after $T_\ast$. A single smooth test, normalisable through any fixed finite derivative order, detects failure at $-1$ arbitrarily close to explosion.

## Read the Lean statement

Start with [Audit.global_statement](../Audit.lean#L136). It chooses a concrete localised heat kernel with cancellations through parabolic degree three and spells out the Duhamel equations.

- [Six.CanonicalLift](../GPAM/CanonicalModel.lean#L35) includes the classical heat equation for the potential, the zero-past Gaussian convolution, subtraction of the smooth kernel remainder and the ordinary product at the second level. The theorem chooses the drivers, constants, models, global approximating solutions and lifted solution before the exponents.
- [Six.renorm_action](../GPAM/CanonicalModel.lean#L67) subtracts one constant on $(\mathcal I\Xi)\Xi$ and fixes the other columns and the re-expansion maps. The constants tend to $+\infty$. The [drivers eventually exceed every fixed sup-norm bound](../GPAM/EndpointConsequences.lean#L79).
- [Six.StripConvergence](../GPAM/StripConvergence.lean#L18) controls all six realisations and the common re-expansion maps on every compact time interval, uniformly on the spatial cover. The tests may extend past the edges of the interval. [Six.StripBounds](../GPAM/StripBounds.lean#L23) gives bounds for each approximant and the limiting model.
- [Six.Range and Six.Cutoffs](../GPAM/SixJets.lean#L21) specify the ranges of $\beta,\gamma,\eta$ and classify the retained symbols in the [forest grammar](../GPAM/Symbols.lean). The solution uses $1,\mathcal I\Xi,X$. The forcing uses $\Xi,(\mathcal I\Xi)\Xi,X\Xi$. Only $\mathcal I\Xi$ survives integration below $\gamma$.
- [Six.LiftedExplosion](../GPAM/AllTimes.lean#L54) includes the weighted bounds, smoothness of the leading solution, reconstruction, periodic coefficients, uniqueness on each closed window and exclusion of longer lifetimes. Any admissible bound diverges as $S\uparrow T_\ast$ already on $[-1,1]$ in space. No equation after explosion enters the contradiction.

## The transport term in Remark 2.2

[Figure 7](finite-time-blow-up.pdf#page=8) shows the action of the derivative of the angular field $B$ on a unit tangent. The vector $e$ points along the leading profile $w=R e(x)$. The corrected solution $u=w+v$ can have a slightly different direction. In [Remark 2.2](../counterexample.tex#L528) the projection is onto $e$.

For $R\ge 2R_0$, the [coefficient identity](../GPAM/Blowup.lean#L77) gives $g(u)=be$. Differentiation along the circle and periodic integration by parts give

$$
Dg(u)\partial_x u=R D_w B(w)e^\perp=b_x e+b e^\perp,\qquad
\langle W_x b_x\rangle=\langle \xi b\rangle=A\langle b^2\rangle=A.
$$

Lean proves the [polar formula for $B$](../GPAM/Angular.lean#L29), the [derivative of the direction](../GPAM/Profile.lean#L39), the [mean square and the identity $\xi=-W_{xx}$](../GPAM/Oscillation.lean#L91). The transport calculation and the comparison with scalar extrema are explained in the paper. The proof of explosion uses the [bounded correction](../GPAM/Blowup.lean#L88) directly.

## Two approximations

| Family | Subtraction | What the proof establishes |
|---|---|---|
| [Canonical lifts](../GPAM.lean#L72) | A single scalar $\kappa_n$ for each smooth driver $\zeta_n$ | Both model sectors converge on every strip. Each equation has a [unique global continuous periodic mild solution](../GPAM/GlobalEquation.lean#L18) with the original initial data. |
| [Truncations of Proposition 4.1](../GPAM/AllTimes.lean#L27) | The smooth field $C^n(t,x)$ | The equations also have global mild solutions. For each $S\lt T_\ast$ the models agree exactly on the past through $S$ and the trajectories agree on $[0,S]$ for all sufficiently large $n$. |

The canonical family has an oscillatory perturbation. No exact stabilisation of its trajectories is asserted. For each fixed approximation the reaction is bounded and globally Lipschitz in the state, uniformly in time and space. The constants can depend on the index. The proof uses a contraction in an exponentially weighted supremum norm on the full half-line. It establishes mild solvability without a separate classical regularity theorem for the approximating trajectories.

## Proof map

| Manuscript | Lean entry points | What is checked |
|---|---|---|
| §1, Scope | [GlobalReaction](../GPAM/GlobalReaction.lean#L39), [GlobalFlow](../GPAM/GlobalFlow.lean#L172), [GlobalEquation](../GPAM/GlobalEquation.lean#L37) | Bounded Lipschitz reaction, global mild existence, initial value and uniqueness. |
| §2.1 | [Normalization](../GPAM/Normalization.lean), [Weights](../GPAM/Weights.lean), [Oscillation](../GPAM/Oscillation.lean) | Smooth disjoint bumps, an exact partition into neighbouring frequencies and two cancellations. |
| §2.2 and Lemma 2.1 | [FourierResponse](../GPAM/FourierResponse.lean), [Correction](../GPAM/Correction.lean), [PaperEstimates](../GPAM/PaperEstimates.lean#L50) | Fourier solution, termwise differentiation, heat equation and bounds on every derivative with powers of $\log n$. |
| §2.3 | [Transfer](../GPAM/Transfer.lean), [Blowup](../GPAM/Blowup.lean) | Construction of the state coefficient, both classical equations, bounded radial error and uniform explosion. |
| [Remark 2.2](#the-transport-term-in-remark-22) | [Angular](../GPAM/Angular.lean#L29), [Oscillation](../GPAM/Oscillation.lean#L91) | Inputs to the geometric explanation. The assembled transport calculation is informal. |
| §3 and Lemma 3.1 | [SourceIntervals](../GPAM/SourceIntervals.lean), [TimeSlicing](../GPAM/TimeSlicing.lean) | Active intervals, time slicing, embedding, multiplier estimate and strip localisation. |
| Proposition 3.2 | [SpatialProposition](../GPAM/SpatialProposition.lean#L18), [SpatialRates](../GPAM/SpatialRates.lean#L119), [SpatialLevel](../GPAM/SpatialLevel.lean#L112) | Spatial convergence of the driver and mean-zero product, parabolic potential convergence and the centred bound including differences. |
| Proof of Proposition 3.2 | [SpatialSchauder](../GPAM/SpatialSchauder.lean#L441), [SpatialSchauderIdentity](../GPAM/SpatialSchauderIdentity.lean#L77) | The extra regularity of the difference between the singular potential and the spatial primitive, proved for these data. |
| Remarks 3.3 and 3.4 | [TimeRegular](../GPAM/TimeRegular.lean#L55), [Threshold](../GPAM/Threshold.lean), [SpatialRates](../GPAM/SpatialRates.lean#L63) | Smooth dependence on time in the spatial norms and failure of the endpoint bounds. |
| §3 | [HeatBounds](../GPAM/HeatBounds.lean), [FullHeatFormula](../GPAM/FullHeatFormula.lean), [WeakPotential](../GPAM/WeakPotential.lean), [KernelLimit](../GPAM/KernelLimit.lean) | Gaussian formula, weak heat equation on the plane, primitive identity and smooth kernel correction. |
| §4.1 | [SixModel](../GPAM/SixModel.lean), [SixIntegration](../GPAM/SixIntegration.lean), [SixPeriodic](../GPAM/SixPeriodic.lean) | Both sectors' realisations, re-expansions, model bounds and convergence, admissibility identities and descent to the circle. |
| Propositions 3.2 and 4.1 | [EntireKernel](../GPAM/EntireKernel.lean#L153), [EntireBounds](../GPAM/EntireBounds.lean#L101), [SpatialProduct](../GPAM/SpatialProduct.lean#L28), [EntireModel](../GPAM/EntireModel.lean#L41), [EntirePast](../GPAM/EntirePast.lean#L65) | All ordered derivatives, global bounds for the whole remainder, distributional convergence, temperedness and exact past agreement. |
| §4.1 | [SmoothPotential](../GPAM/SmoothPotential.lean), [SmoothAdjusted](../GPAM/SmoothAdjusted.lean), [SmoothWindow](../GPAM/SmoothWindow.lean) | Joint smoothness, stability of the fields and equality of forcing columns on every compact test in the smooth past. |
| Lemma 4.2 | [WaveCarrier](../GPAM/WaveCarrier.lean), [WaveTesting](../GPAM/WaveTesting.lean), [WaveHeat](../GPAM/WaveHeat.lean), [WaveProducts](../GPAM/WaveProducts.lean) | The perturbation vanishes at noise regularity. Its product with its heat potential contributes half the squared amplitude. |
| Lemma 4.2 | [WaveKernel](../GPAM/WaveKernel.lean), [WaveLift](../GPAM/WaveLift.lean), [WaveLocal](../GPAM/WaveLocal.lean), [WaveApproximation](../GPAM/WaveApproximation.lean) | Transfer of the heat operator through the convolution, the variable amplitude and estimates on a fixed strip. |
| Lemma 4.2 | [MovingAmplitude](../GPAM/MovingAmplitude.lean#L92), [MovingCorrection](../GPAM/MovingCorrection.lean#L45), [MovingRates](../GPAM/MovingRates.lean#L86), [MovingProduct](../GPAM/MovingProduct.lean#L149), [MovingClosure](../GPAM/MovingClosure.lean#L188) | The manuscript's cutoff $\chi(t/n)$, a global $O(n^{-1})$ bound for each mixed derivative of the correction, a spatial bound of order $1/(1+n\lambda)$ for the centred product difference, and model convergence at rate $O(n^{1-\beta})$ on each strip. |
| §§4.1, 4.3 | [CanonicalDensity](../GPAM/CanonicalDensity.lean), [CanonicalDiagonal](../GPAM/CanonicalDiagonal.lean), [CanonicalChange](../GPAM/CanonicalChange.lean), [GlobalLimit](../GPAM/GlobalLimit.lean) | Selection of one sequence for all gradings and restoration of the prescribed heat kernel on the whole time axis. |
| §4.2 | [ParabolicTaylor](../GPAM/ParabolicTaylor.lean), [JetBounds](../GPAM/JetBounds.lean), [JetComposition](../GPAM/JetComposition.lean) | Taylor cancellation for the lift and the weighted composition estimate for arbitrary modelled jets. |
| §4.2 | [JetContinuity](../GPAM/JetContinuity.lean), [JetDiagonal](../GPAM/JetDiagonal.lean), [SixTests](../GPAM/SixTests.lean) | Interior continuity and pointwise and rescaled-test reconstruction estimates of orders $\gamma$ and $\gamma-\beta$, with integrability. |
| Lemma 4.3 | [WindowResults](../GPAM/WindowResults.lean#L139), [WindowDuhamel](../GPAM/WindowDuhamel.lean#L46), [WindowTests](../GPAM/WindowTests.lean#L38), [WindowBoundary](../GPAM/WindowBoundary.lean#L18) | Arbitrary closed smooth windows, local composition and forcing reconstruction up to the terminal boundary. |
| §§4.2–4.3 | [Duhamel](../GPAM/Duhamel.lean), [MildUnique](../GPAM/MildUnique.lean), [Projected](../GPAM/Projected.lean), [Maximal](../GPAM/Maximal.lean) | The Gaussian heat semigroup, identification of the fixed point on smooth windows, uniqueness, stability and exclusion of longer lifetimes. |

## Conventions and scope

[Lemma 4.2](../GPAM/MovingClosure.lean#L188) treats arbitrary smooth periodic inputs $\xi,C$ of compact time support, a prescribed smooth causal periodic remainder with bounded derivatives, and any fixed $\kappa\gt \sup C$. The amplitude $\chi(t/n)\sqrt{2(\kappa-C)}$ has uniformly bounded derivatives. The second level contributes $\kappa-C$ on each fixed strip in the limit. Subtracting $\kappa$ leaves $-C$. One sequence works for every grading.

The [diagonal proof of Theorem 1.1](../GPAM/CanonicalDiagonal.lean#L70) uses a separate approximation on each fixed strip. The proof derives the common source band and derivative bounds from the constructed truncations and [restores the prescribed global kernel](../GPAM/CanonicalChange.lean#L70) after local estimates. Lemma 4.2 is proved independently with the moving cutoff and the stated rate.

The Lean kernel argument $K$ denotes the **smooth remainder** $\widehat K$ in the paper. Taking zero gives the full periodic heat potential. For the localised choice, [Moment.decomposition](../GPAM/MomentKernel.lean#L63) constructs a plane kernel with cancellations through any prescribed finite order. [Moment.periodic_decomposition](../GPAM/PeriodicKernel.lean#L140) supplies the periodic splitting and bounds all derivatives of the remainder.

For the limiting driver $\xi=-\partial_x^2 W$, Lean proves the [singular convolution identity](../GPAM/SingularKernel.lean#L139) on all compact smooth tests, including those crossing $T_\ast$. It constructs [Schwartz-dual extensions](../GPAM/EntireSchwartz.lean#L105) on the cover. The [model estimates](../GPAM/LocalTopology.lean#L19) use smooth compact tests with [spatial derivatives bounded through order two](../GPAM/Spacetime.lean#L24). For the driver Lean also constructs an action on [compact $C^2$ tests](../GPAM/BesovTests.lean#L221). See the [comparison of conventions](ERRATA-AND-DEVIATIONS.md) for the precise scope of these statements.

On $t\lt T_\ast$, [ActualIntegration](../GPAM/ActualIntegration.lean#L123) constructs all three localised integrals on the cover, including the spatial polynomial times the noise. [IntegratedColumns](../GPAM/IntegratedColumns.lean#L144) checks the re-expansions, Taylor subtractions and projection to the coordinates of §4.2. The analytic extension theorem for arbitrary regularity structures, the full abstract lifted heat operator and estimates for the two omitted integrals across explosion remain outside the proof. The result concerns deterministic enhancements of time-dependent noise. It makes no claim about a prescribed random BPHZ lift or time-independent noise.

## Beyond the six symbols

[Remark 4.4](../counterexample.tex#L1219) for $1\lt \beta<2$ is partially formalised. [GPAM.exists_blowup_with_convergent_data](../GPAM.lean#L198) gives the common example and convergence results for the decorated power family $X_0^r X_1^\ell (\mathcal I\Xi)^k\Xi$ with a compact-time kernel remainder. For these truncations [PowerSector](../GPAM/PowerSector.lean#L34) controls realisations with polynomial decorations and re-expansions for pure powers.

For the first nested symbol $\mathcal I((\mathcal I\Xi)\Xi)\Xi$, [NestedRegrading](../GPAM/NestedRegrading.lean#L31) proves the degree and the change at $\beta=3/2$. [NestedColumn](../GPAM/NestedColumn.lean#L57) and [NestedIntegration](../GPAM/NestedIntegration.lean#L44) give the smooth realisation, re-expansion, Taylor convention, diagonal cancellation and exact stabilisation on earlier windows. The proof of [uniform regrading](../GPAM/UniformRegrading.lean#L88) assumes convergence of the required Taylor coefficients in the auxiliary grading. Estimates for all nested symbols across explosion, convergence of those coefficients, canonical closure for the enlarged model and the full weighted solution at rougher gradings remain open in this formalisation.
