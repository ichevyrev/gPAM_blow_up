# Errata and deviations

[Manuscript](../counterexample.tex) · [Fidelity audit and source hashes](../FIDELITY_AUDIT.md) · [Proof map](lean-proof.md#proof-map)

This comparison uses the manuscript in this repository. An erratum means a mathematical assertion requiring correction. A deviation describes a convention, a change of proof, or a difference in scope. The table counts each topic once. Editorial changes are excluded.

| Source | Known mathematical errata | Deviations |
|---|---:|---:|
| *Finite-time blow-up for vector-valued multiplicative heat equations* | 0 | 6 |

## Manuscript

### Errata

None identified in this comparison. The proof of [Theorem 1.1](../GPAM.lean#L143) uses only `propext`, `Classical.choice` and `Quot.sound`.

### Deviations

1. **§§1–2, state and time.** The paper identifies the plane with the complex numbers and starts the construction with explosion at time one. Lean uses real derivatives on $\mathbb C$ throughout. [`radius` and `radial`](../GPAM/Profile.lean#L17) take the translated explosion time $T$ directly. This incorporates the time shift into the formulas.
2. **Lemma 2.1 and Remark 2.2, estimates and interpretation.** For $m\ne0$, the paper illustrates $|1+mn|\ge n-1$ and uses the weaker $n/2$ bound in the proof. [Modes](../GPAM/Modes.lean#L16) proves the latter directly. The [joint derivative estimate](../GPAM/PaperEstimates.lean#L50) has the stated logarithmic power. The [transport calculation](lean-proof.md#the-transport-term-in-remark-22) explains the example after its construction. Lean proves the inputs and obtains explosion directly from the bounded correction.
3. **§3, test functions.** The [slicing theorem](../GPAM/TimeSlicing.lean#L388) starts from spatial distributions acting on compact $C^2$ tests, measurable against fixed tests, with the spatial bound almost everywhere. For the driver, [`RealBump.noise_orderTwo`](../GPAM/BesovTests.lean#L221) constructs the extension explicitly. The [model topology](../GPAM/LocalTopology.lean#L19) tests smooth compact functions with spatial derivatives controlled through order two on a unit rectangle. This includes smooth tests from the parabolic unit ball. The general density argument and Littlewood–Paley equivalence are outside the formalisation.
4. **Proposition 3.2, heat estimates.** The paper invokes convolution bounds. Lean derives the needed convergence for this family directly, including the [identity for the difference between the two potentials](../GPAM/SpatialSchauderIdentity.lean#L77) and [bounds on the smooth remainder](../GPAM/EntireKernel.lean#L153). The [periodic kernel construction](../GPAM/PeriodicKernel.lean#L140) proves the derivative bounds using decay and mass estimates.
5. **Lemma 4.2 and §4.3, diagonal argument.** [`Six.canonical_density_moving`](../GPAM/MovingClosure.lean#L188) proves the moving-cutoff lemma independently. The [main proof](../GPAM/CanonicalDiagonal.lean#L40) uses a separate approximation on each strip for the specific truncations. It then [restores the original remainder](../GPAM/CanonicalChange.lean#L70). The conclusion still has one kernel and one approximating sequence for all admissible exponents.
6. **§4.2, projection.** The paper explains the coordinate equation using abstract integration. Lean [constructs the three integrals](../GPAM/ActualIntegration.lean#L123) on the smooth past and [computes the Taylor projection](../GPAM/IntegratedColumns.lean#L144). It proves the projected fixed point used in the theorem. The general analytic extension theorem and bounds across explosion for the two higher integrals are outside this result.

## Scope of the comparison

The main proof follows the construction, heat estimates, model convergence and closed-window uniqueness. The [audit](../FIDELITY_AUDIT.md) distinguishes intermediate results proved independently from results used by the final proof. [Remark 4.4](lean-proof.md#beyond-the-six-symbols) is a sketch with a partial Lean development. The papers cited for background and general theory are references, outside the count above.
