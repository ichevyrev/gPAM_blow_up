module

public import GPAM.Gaussian
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Gaussian integration by parts for the heat average

The derivative falling on the spatial argument of the heat average
introduces a Gaussian moment. Integration by parts converts it to the
heat average of the second spatial derivative.
-/

public section
noncomputable section

open Real MeasureTheory Filter

namespace GPAM

private theorem density_derivative (z : ℝ) :
    HasDerivAt density (-2 * z * density z) z := by
  unfold density
  convert (((hasDerivAt_pow 2 z).const_mul (-1)).exp.const_mul (√π)⁻¹) using 1
  norm_num
  ring

private theorem density_derivative_integrable :
    Integrable (fun z : ℝ => -2 * z * density z) := by
  refine (density_moment.const_mul 2).mono' (by unfold density; fun_prop)
    (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (density_pos z), abs_neg,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact le_of_eq (by ring)

/-- Gaussian integration by parts for the rescaled first derivative, with
real differentiation and a complex-valued spatial profile. -/
theorem density_parts {v : ℝ → ℂ} {B h : ℝ} (hh : 0 < h) (hv : ContDiff ℝ 2 v)
    (hd : ∀ x, ‖deriv v x‖ ≤ B) (hdd : ∀ x, ‖deriv (deriv v) x‖ ≤ B) (x : ℝ) :
    (∫ z : ℝ, density z • ((z / √h) • deriv v (x + 2 * √h * z))) =
      heatAverage h (deriv (deriv v)) x := by
  let a := 2 * √h
  have ha : 0 < a := by unfold a; positivity
  let w (z : ℝ) := a⁻¹ • deriv v (x + a * z)
  let w' (z : ℝ) := deriv (deriv v) (x + a * z)
  have hw (z : ℝ) : HasDerivAt w (w' z) z := by
    have hg : HasDerivAt (fun u : ℝ => x + a * u) a z :=
      (hasDerivAt_const_mul a).const_add x
    have he := ((hv.differentiable_deriv_two (x + a * z)).hasDerivAt.scomp z hg).const_smul a⁻¹
    rw [inv_smul_smul₀ ha.ne'] at he
    exact he
  have hwc : Continuous w := continuous_iff_continuousAt.mpr fun z => (hw z).continuousAt
  have hwc' : Continuous w' := by
    have he : ContDiff ℝ 1 (deriv v) := hv.deriv'
    exact (he.continuous_deriv le_rfl).comp
      (continuous_const.add (continuous_const.mul continuous_id))
  have hwB : ∀ᵐ z : ℝ, ‖w z‖ ≤ ‖a⁻¹‖ * B :=
    Eventually.of_forall fun z =>
      (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_left (hd _) (norm_nonneg _))
  have he := integral_bilinear_hasDerivAt_right_eq_neg_left_of_integrable
    (L := ContinuousLinearMap.lsmul ℝ (E := ℂ) ℝ) (u := density)
    (u' := fun z => -2 * z * density z) (v := w) (v' := w')
    (fun z _ => density_derivative z) (fun z _ => hw z)
    (density_integrable.smul_bdd B hwc'.aestronglyMeasurable (Eventually.of_forall fun z => hdd _))
    (density_derivative_integrable.smul_bdd _ hwc.aestronglyMeasurable hwB)
    (density_integrable.smul_bdd _ hwc.aestronglyMeasurable hwB)
  simp only [ContinuousLinearMap.lsmul_apply] at he
  change _ = ∫ z : ℝ, density z • w' z
  rw [he, ← integral_neg]
  congr 1
  funext z
  unfold w a
  rw [smul_smul, smul_smul, ← neg_smul]
  congr 1
  field_simp

end GPAM
