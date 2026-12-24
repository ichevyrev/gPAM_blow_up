module

public import GPAM.Periodic
public import GPAM.Normalization
public import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# The spatial potential

Periodization commutes with differentiation for the profiles supported inside
the chosen arc. Two applications of the chain rule then recover the driver
from the potential in §2.1 of `counterexample.tex` at each fixed time.
-/

public section

open scoped ContDiff

namespace GPAM

/-- On the arc, even the local formulas at the seam differ only by a translation. -/
theorem deriv_per {F : ℝ → ℝ} (hF : tsupport F ⊆ arc) :
    deriv (per F) = per (deriv F) := by
  funext x
  rw [(per_local hF x).deriv_eq, deriv_comp_sub_const]
  rfl

/-- The periodic potential and profile retain the real-line derivative identity. -/
theorem per_neg_deriv_deriv {F f : ℝ → ℝ} (hF : tsupport F ⊆ arc)
    (hf : ∀ x, f x = -deriv (deriv F) x) (x : ℝ) :
    per f x = -deriv (deriv (per F)) x := by
  rw [deriv_per hF, deriv_per (tsupport_deriv_subset.trans hF)]
  exact hf _

/-- First derivative of a finite spatial potential with arbitrary coefficients. -/
theorem hasDerivAt_potential (P : ℕ → ℝ) (a : ℝ) (S : Finset ℕ) (F : ℝ → ℝ)
    (hF : Differentiable ℝ F) (x : ℝ) :
    HasDerivAt (fun y : ℝ => a * (∑ j ∈ S, P j / ((2 : ℝ) ^ j) ^ 2 * F (2 ^ j * y)))
      (a * (∑ j ∈ S, P j / (2 : ℝ) ^ j * deriv F (2 ^ j * x))) x := by
  apply HasDerivAt.const_mul
  apply HasDerivAt.fun_sum
  intro j _
  have h := (hF (2 ^ j * x)).hasDerivAt.comp x (hasDerivAt_const_mul ((2 : ℝ) ^ j))
  apply (h.const_mul (P j / ((2 : ℝ) ^ j) ^ 2)).congr_deriv
  field_simp

/-- The factor `1/n²` in the potential cancels exactly after two derivatives. -/
theorem hasDerivAt_deriv_potential (P : ℕ → ℝ) (a : ℝ) (S : Finset ℕ) (F : ℝ → ℝ)
    (hF : ContDiff ℝ ∞ F) (x : ℝ) :
    HasDerivAt (deriv (fun y : ℝ => a * (∑ j ∈ S, P j / ((2 : ℝ) ^ j) ^ 2 * F (2 ^ j * y))))
      (a * (∑ j ∈ S, P j * deriv (deriv F) (2 ^ j * x))) x := by
  obtain ⟨hd, hd'⟩ := contDiff_infty_iff_deriv.mp hF
  have hdd := (contDiff_infty_iff_deriv.mp hd').1
  rw [funext fun y => (hasDerivAt_potential P a S F hd y).deriv]
  apply HasDerivAt.const_mul
  apply HasDerivAt.fun_sum
  intro j _
  have h := (hdd (2 ^ j * x)).hasDerivAt.comp x (hasDerivAt_const_mul ((2 : ℝ) ^ j))
  apply (h.const_mul (P j / (2 : ℝ) ^ j)).congr_deriv
  field_simp

/-- At fixed time, `ξ = -∂ₓ² W` for any finite set of active dyadic frequencies. -/
theorem driver_eq_neg_deriv_deriv_potential (P : ℕ → ℝ) (a : ℝ) (S : Finset ℕ) (F f : ℝ → ℝ)
    (hF : ContDiff ℝ ∞ F) (hf : ∀ x, f x = -deriv (deriv F) x) (x : ℝ) :
    a * (∑ j ∈ S, P j * f ((2 : ℝ) ^ j * x)) =
      -deriv (deriv (fun y : ℝ => a * (∑ j ∈ S, P j / ((2 : ℝ) ^ j) ^ 2 * F (2 ^ j * y)))) x := by
  simp only [(hasDerivAt_deriv_potential P a S F hF x).deriv, hf, mul_neg, Finset.sum_neg_distrib]

/-- The profiles constructed from the two real bumps satisfy the spatial equation. -/
theorem RealBump.driver_eq {F f c : ℝ → ℝ} (h : RealBump F f c)
    (P : ℕ → ℝ) (a : ℝ) (S : Finset ℕ) (x : ℝ) :
    a * (∑ j ∈ S, P j * per f ((2 : ℝ) ^ j * x)) =
      -deriv (deriv (fun y : ℝ => a * (∑ j ∈ S, P j / ((2 : ℝ) ^ j) ^ 2 *
        per F (2 ^ j * y)))) x :=
  driver_eq_neg_deriv_deriv_potential P a S (per F) (per f)
    (per_smooth h.support_F h.smooth_F) (per_neg_deriv_deriv h.support_F h.f_eq) x

end GPAM
