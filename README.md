# Finite-time blow-up for vector-valued multiplicative heat equations

**Ilya Chevyrev**

**[Read the paper (PDF)](docs/finite-time-blow-up.pdf)** · [LaTeX source](counterexample.tex) · [Lean proof](GPAM.lean#L49) · [Fidelity audit](FIDELITY_AUDIT.md) · [Verification](#verify-the-formalisation)

We construct a two-component solution of a multiplicative heat equation on the circle that blows up in finite time. The forcing coefficient is smooth and bounded with all derivatives bounded. We use a single scalar driver $\xi$ belonging to $L^\infty_t\mathcal C_x^{-1-\varepsilon}$ for every $\varepsilon>0$.

We interpret the equation in the sense of regularity structures. The model we construct over $\xi$ is defined globally and lies in the closure of renormalised canonical lifts of smooth drivers. **Every approximating equation has a global solution, yet the solution for the limiting model blows up.**

## Main result

Let $\mathbb T=\mathbb R/(2\pi\mathbb Z)$. We study the vector-valued generalised parabolic Anderson model (gPAM)

$$
(\partial_t-\partial_x^2)u=g(u)\,\xi,\qquad
u(0,\cdot)=u_0,\qquad u(t,x)\in\mathbb R^2.
$$

[Theorem 1.1](counterexample.tex#L77) gives a coefficient $g\in C_b^\infty(\mathbb R^2;\mathbb R^2)$, smooth initial data $u_0$, a scalar driver $\xi$ and a finite time $T_\ast>0$. The driver has compact support in time, is smooth before $T_\ast$ and vanishes for $t\ge T_\ast$. It fails to have parabolic regularity $-1$ even locally near the explosion.

For every choice of exponents

$$
1\lt \beta<4/3,\qquad \beta\lt \gamma<4-2\beta,\qquad 0\lt \eta<2-\beta,
$$

we construct an admissible model on $\mathbb R\times\mathbb T$ with noise homogeneity $-\beta$. For this model the equation has a unique maximal solution in $\mathcal D^{\gamma,\eta}([0,T_\ast)\times\mathbb T)$. Its reconstruction satisfies

$$
u(t,x)=r(t)(\cos x,\sin x)+O(1),\qquad
r(t)=\exp\!\left(\frac{1}{T_\ast-t}\right).
$$

The error is uniform in $t$ and $x$, and the trajectory is independent of $\beta,\gamma,\eta$. A single sequence of smooth drivers $\zeta_N$ and constants $\kappa_N$ works for all these exponents. Subtracting $\kappa_N$ from the realisation of $(\mathcal I\Xi)\Xi$ in each canonical lift gives convergence in the model topology on every compact time interval.

The example concerns a time-dependent driver. We make no claim for time-independent spatial noise or the BPHZ lift of a prescribed random noise.

## Idea of the construction

At each fixed time the leading profile $w(t,x)=r(t)(\cos x,\sin x)$ traces a circle. Only its direction varies in space, yet $|\partial_x w|=|w|=r(t)$ tends to infinity as $t\uparrow T_\ast$. A smooth scalar function of constant magnitude on the circle must be constant.

We use the radius and angle of the state to encode a rapidly oscillating function $b(t,x)$ with spatial mean zero and mean square one. Writing $e(x)=(\cos x,\sin x)$ and $A=r'+r$, we set $\xi=Ab$ and arrange that $g(u)=be$. Then

$$
g(u)\,\xi=Ae+A(b^2-1)e.
$$

The first term produces exactly the leading profile, since $(\partial_t-\partial_x^2)(re)=Ae$. The second oscillates at frequencies of order $r$, so the heat equation reduces its size by a factor of order $r^{-2}$. The resulting correction is small enough that we can still recover time and angle from the state and define $g$ as a function of $u$ alone.

[Remark 2.2 and Figure 7](counterexample.tex#L528) explain why a scalar maximum principle argument breaks down. At a spatial maximum of $|u|^2$, the derivative $\partial_x u$ can still be large and tangent to the circle through $u$. The matrix $Dg(u)$ can turn this derivative into a force with a radial component.

[Section 2](counterexample.tex#L278) constructs the coefficient, the data and the exploding trajectory. [Section 3](counterexample.tex#L555) proves spatial estimates uniform in time and deduces the parabolic model bounds. [Section 4](counterexample.tex#L781) constructs the model, proves approximation by renormalised canonical lifts and identifies the solution.

## Lean formalisation

The Lean 4 formalisation covers Theorem 1.1, every numbered lemma and proposition, and Remarks 3.3 and 3.4. The geometric interpretation in Remark 2.2 is an explanatory calculation in the paper.

[GPAM.exists_gpam_blowup_global](GPAM.lean#L49) proves Theorem 1.1 using the explicit six-symbol formulation of Section 4. [GPAM.exists_gpam_blowup_localised](GPAM.lean#L143) supplies the localised heat kernel with the required moment cancellations.

[Remark 4.4](counterexample.tex#L1219) sketches the extension to the full singular range $1\lt \beta<2$. This extension is **partially formalised**. The [Lean proof guide](docs/lean-proof.md#beyond-the-six-symbols) describes which parts are proved. Its [proof map](docs/lean-proof.md#proof-map) links the results of Sections 2–4 to the corresponding Lean files.

## Errata and deviations

The [fidelity audit](FIDELITY_AUDIT.md) compares the paper with the Lean statements and explains what the executable checks establish. The [comparison of conventions and proof methods](docs/ERRATA-AND-DEVIATIONS.md) records six differences for this manuscript and no known mathematical errata affecting Theorem 1.1.

## Build the paper

With pdfLaTeX, TikZ and latexmk installed, run the following from the repository root.

```sh
latexmk -pdf counterexample.tex
```

The bibliography is included in the manuscript. The build produces `counterexample.pdf` in the repository root. To refresh the copy linked above, run `cp counterexample.pdf docs/finite-time-blow-up.pdf`.

## Verify the formalisation

The project uses [Lean 4.35.0](lean-toolchain) and [Mathlib at revision 56a005855ea1](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679). [Lake](lakefile.toml) reads the pinned dependencies from [lake-manifest.json](lake-manifest.json).

With Git and [Elan](https://github.com/leanprover/elan) installed, run the following from the repository root. The first command fetches the Mathlib cache for a new checkout.

```sh
lake exe cache get
lake build GPAM
lake env lean Audit.lean
lake env leanchecker --fresh GPAM
```

[Audit.lean](Audit.lean) checks the axiom dependencies of every imported project declaration and allows only `propext`, `Classical.choice` and `Quot.sound`. It also checks for selected declarations in the dependencies of five theorem statements and proofs. The last command replays the GPAM modules in a fresh Lean kernel environment.

### Inspect the main result

```lean
import GPAM

#check GPAM.exists_gpam_blowup_global
#check GPAM.exists_gpam_blowup_localised
#check GPAM.Six.spatial_estimates
#check GPAM.Six.canonical_density_moving
#print axioms GPAM.exists_gpam_blowup_global
```

## Licence

The Lean formalisation, verification scripts and accompanying technical documentation are licensed under the [Apache License 2.0](LICENSE).

The manuscript, including its [LaTeX source](counterexample.tex), figures and [PDF](docs/finite-time-blow-up.pdf), is licensed under the [Creative Commons Attribution 4.0 International License (CC BY 4.0)](LICENSE-MANUSCRIPT).
