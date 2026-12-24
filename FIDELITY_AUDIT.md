# Does the Lean theorem match the paper?

[Paper](docs/finite-time-blow-up.pdf) · [Proof map](docs/lean-proof.md#proof-map) · [Conventions and differences](docs/ERRATA-AND-DEVIATIONS.md) · [Run the checks](README.md#verify-the-formalisation)

**Theorem 1.1 is proved for the explicit six-symbol equation of §4.** Start with [`GPAM.exists_gpam_blowup_localised`](GPAM.lean#L143). It constructs the heat kernel splitting as well as the example. [`GPAM.Audit.global_statement`](Audit.lean#L136) spells out the same conclusion and checks it by direct application of that theorem.

The comparison below concerns the manuscript and Lean sources in this repository. Checking whether the definitions express the mathematics is a reading of the sources. The executable checks at the end establish proof validity and dependencies. Neither check establishes priority or reviews the results cited in the literature survey.

## Which choices are shared?

Both main declarations are closed existence statements with **no input hypotheses**. The proof constructs the model, establishes convergence and uniqueness, and supplies a kernel satisfying the stated conditions.

The order of choices is easiest to see in [`exists_gpam_blowup_global`](GPAM.lean#L49). Its universal statement about a smooth remainder occurs *inside* the conclusion, after the example has been chosen.

| Order | Variable in Lean | Scope and evidence |
|---|---|---|
| 1 | `T` | One positive real lifetime. [§2.1](counterexample.tex#L309) uses a late starting time and renames the remaining lifetime $T_\ast$. |
| 1 | `g` | One map $\mathbb C\to\mathbb C$ with real derivatives. The bound for order zero includes the map itself. [§2.3](GPAM/Blowup.lean#L66) |
| 1 | `a` | One smooth periodic initial profile, equal to $u(0,\cdot)$. [Theorem 1.1](GPAM.lean#L54) |
| 1 | `ξ` | One scalar distribution on the space-time cover. [Driver and spatial slices](GPAM/SpatialDriver.lean#L52) |
| 1 | `u` | One trajectory with a uniform radial error bound and uniform divergence as $t\uparrow T_\ast$. [Profile](GPAM/Profile.lean#L17) |
| 1 | `x` | A representative of the driver, periodic in space, smooth before $T_\ast$ and zero from $T_\ast$ onwards. [SpatialDriver](GPAM/SpatialDriver.lean#L52) |
| 1 | `C` | The variable subtraction, with $C g(u)=0$ along the trajectory. [Cancellation](GPAM/Blowup.lean#L78) |
| 2 | `K` | Any smooth causal periodic remainder $\widehat K$ in the paper. [The localised version](GPAM.lean#L180) constructs the cutoff $\chi$ and supplies the bounds for every derivative. |
| 3 | `d` | One model over the same driver, on the whole time axis. [Model data](GPAM/Negative.lean#L95) |
| 3 | `ζ` | One sequence of smooth periodic scalar drivers, each compactly supported in time. [CanonicalLift](GPAM/CanonicalModel.lean#L35) |
| 3 | `κ` | One sequence of scalars tending to $+\infty$. [Diagonal choice](GPAM/CanonicalDiagonal.lean#L70) |
| 3 | `Z` | Canonical lifts of precisely those drivers, with the same kernel for every index. [Canonical sequence](GPAM.lean#L72) |
| 3 | `v` | Global mild solutions for those drivers and constants with initial value `a`. [GlobalEquation](GPAM/GlobalEquation.lean#L18) |
| 3 | `U` | One lifted solution with leading coefficient `u`. [LiftedExplosion](GPAM/AllTimes.lean#L54) |
| 4 | $\beta$ | Every $1\lt\beta\lt4/3$. Bounds and convergence on every strip precede the choice of solution exponents. [Model convergence](GPAM.lean#L89) |
| 4 | $\gamma$ | Every $\beta\lt\gamma\lt4-2\beta$. [Retained symbols](GPAM/SixJets.lean#L36) |
| 4 | $\eta$ | Every $0\lt\eta\lt2-\beta$. [Weighted bounds](GPAM/SixJets.lean#L89) |

For a direct check of the kernel choice, follow [`Moment.periodic_decomposition`](GPAM/PeriodicKernel.lean#L140) with degree three. Its conclusion gives the required cancellations, the periodic splitting and bounds on the entire remainder. This discharges the conditions used for the global estimates and the tempered extensions. The model and approximants cannot change when the exponents are chosen later.

## How to check the intermediate claims

The [proof map](docs/lean-proof.md#proof-map) lists the supporting files. These are the mathematical points where a weaker statement could be mistaken for the one in the paper.

| Manuscript | What to compare in Lean |
|---|---|
| [§2.1](counterexample.tex#L280) | The construction [chooses the bumps](GPAM/Normalization.lean#L81). The [oscillation identities](GPAM/Oscillation.lean#L84) give zero mean, mean square one for $R\ge4$, zero cross-contribution of the subtraction and $\xi=-W_{xx}$. |
| [Lemma 2.1](counterexample.tex#L427) | [Fourier response](GPAM/FourierResponse.lean#L28) and [correction estimates](GPAM/PaperEstimates.lean#L50) give boundedness and the joint derivative rate $R^{m-1}(\log R)^{2m+3}$ for $m\ge1$. The inverse map and [coefficient construction](GPAM/Blowup.lean#L38) turn the profile into an autonomous equation. |
| [Remark 2.2](counterexample.tex#L528) | **Explanatory.** The inputs are formalised. The [calculation below](#transport-term) checks the sign and the projection separately. |
| [Lemma 3.1](counterexample.tex#L606) | [Time slicing](GPAM/TimeSlicing.lean#L450) accounts for the time Jacobian, obtains the exponent $\sigma$ and gains $\alpha$ for the multiplier. [Strip localisation](GPAM/TimeSlicing.lean#L120) uses a unit margin on both sides. |
| [Proposition 3.2](counterexample.tex#L650) | [SpatialEstimates](GPAM/SpatialProposition.lean#L18) controls $\xi^N,E^N,Q^N$ at orders $-\beta,2-2\beta,2-\beta$. The centred spatial bound is uniform over both centres and scales. Its difference estimate allows $N,M$ to vary independently past one cutoff. [SpatialRates](GPAM/SpatialRates.lean#L119) gives convergence in the essential supremum norm. |
| [Remark 3.3](counterexample.tex#L735) | [Time regularity](GPAM/TimeRegular.lean#L55) is smoothness on the entire real line in the sup norm of normalised spatial tests for $\xi,E$ and of values and scaled spatial differences for $Q$. |
| [Remark 3.4](counterexample.tex#L763) | [Local failure](GPAM/EndpointConsequences.lean#L26) uses a fixed test with centres approaching $(T_\ast,0)$. [Spatial failure](GPAM/SpatialRates.lean#L63) excludes an almost-everywhere bound. The [driver](GPAM/SpatialDriver.lean#L52) has all the claimed lower regularities. |
| [Proposition 4.1](counterexample.tex#L845) | [EntireModel](GPAM/EntireModel.lean#L18) includes distributional convergence, periodicity, temperedness, model convergence and exact earlier agreement. [SpatialProduct](GPAM/SpatialProduct.lean#L28) identifies the uncentred model product $E+Y\xi$ across explosion. |
| [Lemma 4.2](counterexample.tex#L910) | [Moving cutoff](GPAM/MovingClosure.lean#L188) takes arbitrary compact-time smooth periodic inputs and fixed $\kappa\gt\sup C$. Its pointwise strict inequality is equivalent here because $C$ attains its maximum. The cutoff and sequence precede $\beta$. The rate is $O(n^{1-\beta})$ on each fixed strip. |
| [Lemma 4.3](counterexample.tex#L1121) | [ClosedPresentation](GPAM/WindowResults.lean#L29) asks for smooth data on the closed window only. [Unique lift](GPAM/WindowResults.lean#L139) fixes the trace of the leading coefficient and all three coefficients at every positive elapsed time through the right endpoint. |
| [Remark 4.4](counterexample.tex#L1219) | **Partial.** See [the precise boundary](#beyond-the-main-range) below. |

### Transport term

For $R\ge 2R_0$, the [coefficient identity](GPAM/Blowup.lean#L77) is $g(u)=B(R e)=b e$. Differentiating in space gives $Dg(u)u_x=R D_wB(w)e^\perp=b_x e+b e^\perp$. At $R=n$, Figure 7 therefore has components $f'(nx)$ and $f(nx)/n$. The image need not be exactly radial.

With $\xi=-W_{xx}$, the product rule gives $Lu=-\partial_x(g(u)W_x)+W_x Dg(u)u_x$. Projecting **the second term** onto the direction $e$ of the leading profile and integrating by parts on the circle yields

$$
\langle W_x b_x\rangle=\langle\xi b\rangle=A\langle b^2\rangle=A=R'+R.
$$

At a spatial maximum of $|u|^2$, orthogonality to $u$ leaves room for a nonzero derivative. This observation and the calculation above explain the construction. The Lean proof of explosion uses the radial lower bound directly.

## Model, solution and lifetime

- **Model.** [The six degrees](GPAM/SixJets.lean#L36) determine the two cutoffs. The [re-expansion matrix](GPAM/Negative.lean#L68) uses the increments of $Q$ and of the spatial coordinate on the cover. [StripConvergence](GPAM/StripConvergence.lean#L18) quantifies over each basis vector in both sectors and the common re-expansion entries. Only the test centre must lie in the time strip. [Admissibility](GPAM/SixIntegration.lean#L59) is supplemented by the [singular convolution identity](GPAM/SingularKernel.lean#L131) on tests crossing the explosion time.
- **Canonical sequence.** The [zero-past Gaussian integral](GPAM/CanonicalModel.lean#L35) fixes the potential. [Renormalisation](GPAM/CanonicalModel.lean#L67) changes only the product column by $-\kappa_n$ and preserves the re-expansions. For each index, [boundedness and the Lipschitz estimate](GPAM/GlobalReaction.lean#L39) hold uniformly in time and space. The constants can depend on the index. [The global fixed point](GPAM/GlobalFlow.lean#L172) gives a continuous periodic mild solution with [uniqueness on every common interval](GPAM/GlobalEquation.lean#L26).
- **Variable subtraction.** [Stabilisation](GPAM/AllTimes.lean#L38) uses the actual truncations $\xi^N,C^N$. For every $S\lt T_\ast$, all sufficiently large $N$ give [agreement of all six columns and the re-expansions for base points and test supports through $S$](GPAM/EntirePast.lean#L58), and the solutions agree on $[0,S]$. No such exact agreement is claimed for the canonical sequence.
- **Fixed point.** [Weighted increments](GPAM/SixJets.lean#L89) reproduce (18)–(19) after multiplication by the weight. Bounds on spatial boxes suffice for periodic jets since increments are local. [Composition](GPAM/JetComposition.lean#L190) and [tested reconstruction](GPAM/WindowBoundary.lean#L18) apply to arbitrary jets under their stated bounds. The endpoint estimate uses tests supported inside the window. The diagonal is $\xi v_0-Cv_1$. [Actual integrals](GPAM/ActualIntegration.lean#L123) and [Taylor projection](GPAM/IntegratedColumns.lean#L144) give the coordinates of (23) on the smooth past.
- **Maximality.** [LiftedExplosion](GPAM/AllTimes.lean#L54) gives uniqueness on each closed window and divergence of the bound already on one fixed spatial box. A larger weighted solution would supply a finite bound at $T_\ast$. Agreement on earlier intervals contradicts the uniform radial divergence. [MaximalAt](GPAM/Maximal.lean#L47) imposes no post-explosion equation in this obstruction.

### Beyond the main range

[The partial theorem](GPAM.lean#L198) uses the same example with an auxiliary grading. [PowerSector](GPAM/PowerSector.lean#L34) treats decorated power realisations and pure-power re-expansions for truncations with compact-time remainder. [Integration of the product](GPAM/NestedIntegration.lean#L60) gives $\mathcal I((\mathcal I\Xi)\Xi)$, the primitive used in the [first nested forcing column](GPAM/NestedColumn.lean#L63). The latter [stabilises on earlier windows](GPAM/NestedColumn.lean#L124). The linear Taylor term is restored at $\beta=3/2$, including equality. [Uniform regrading](GPAM/UniformRegrading.lean#L88) requires convergence of the old jets. [Pointwise lifting](GPAM/PointLift.lean#L86) takes a derivative table as input.

The development leaves open general nested estimates through explosion, convergence of all the required jets and re-expansions, canonical closure for the enlarged model and the complete weighted solution for $4/3\le\beta\lt2$. None is used in Theorem 1.1.

## Reproducing the checks

Use the [README commands](README.md#verify-the-formalisation) from a checkout of this revision. The build used Lean 4.35.0, the nine dependency revisions in the manifest and an empty project build directory. The dependency cache was reused.

| Check | Result for these sources |
|---|---|
| `lake build GPAM` | 223 project modules built. |
| [Axiom traversal](Audit.lean#L8) | 3,958 imported declaration entries, including 3,012 theorem entries and generated lemmas. Every dependency passed the allowlist of `propext`, `Classical.choice` and `Quot.sound`. |
| [Statement and dependency checks](Audit.lean#L177) | 104 axiom reports, 175 named declarations checked and five dependency traversals. |
| `lake env leanchecker --fresh GPAM` | Passed. The fresh kernel replay covered the GPAM root and all its imported constants. The standalone `Audit.lean` is checked by the separate Lean invocation. |

The dependency traversal follows constants in both types and proof terms. The global theorem reaches 2,180 project declarations, the moving product estimate 263, the moving-cutoff lemma 481, the entire-model theorem 1,046 and the localised audit statement 2,272. Each count includes its starting declaration. In particular, the [main diagonal argument](GPAM/CanonicalDiagonal.lean#L40) uses its own approximation on each strip. The moving-cutoff version of Lemma 4.2 is an independent theorem.

### Source fingerprints

These SHA-256 values identify the inputs to this comparison. The last row hashes file checksums in path order. Run these commands from the repository root in a clean checkout.

| Input | SHA-256 |
|---|---|
| [Manuscript](counterexample.tex) | `92114ae498d7e9a5aac01cced28d83e7aa34b2be9a58caaf26b127bd094973f4` |
| [Root theorems](GPAM.lean) | `329fd834093b831dcea499f8727f538f548f3d59ed8c2be69fe1b69da529d151` |
| [Executable audit](Audit.lean) | `797a0fc5a3fec0629bf0c556e1abf31689c1a8493d54f6ee9f2d01e436601cbc` |
| 224 Lean files and three build inputs | `d3f46ba373426ba302c24eb9d8e2ed5471366e675a870436b069626e2b320e78` |

```sh
shasum -a 256 counterexample.tex GPAM.lean Audit.lean
printf '%s\n' Audit.lean GPAM.lean GPAM/*.lean lakefile.toml lake-manifest.json lean-toolchain \
  | LC_ALL=C sort | xargs shasum -a 256 | shasum -a 256
```
