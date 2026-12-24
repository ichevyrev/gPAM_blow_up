module

public import GPAM.Gaussian
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Differentiating a backward heat average

Keeping the Gaussian variable fixed makes the derivative a sum of the time
derivative and one spatial derivative along the moving sampling point. In a
neighborhood strictly below the final time the speed grows at most linearly
in the Gaussian variable, so its first absolute moment suffices.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Set Filter
open scoped Topology

namespace GPAM

variable {u : ℝ → ℝ → ℂ} {b s B : ℝ}

private theorem curve_derivative_eq {t y : ℝ} (hu : ContDiffAt ℝ 2 u.uncurry (t, y)) (v : ℝ) :
    fderiv ℝ u.uncurry (t, y) (1, -v) =
      deriv (fun r ↦ u r y) t - v • deriv (u t) y := by
  have hd := (hu.differentiableAt (by norm_num)).hasFDerivAt
  have ht : HasDerivAt (fun r ↦ (r, y)) (1, 0) t :=
    (hasDerivAt_id' t).prodMk (hasDerivAt_const _ y)
  have hx : HasDerivAt (fun x ↦ (t, x)) (0, 1) y :=
    (hasDerivAt_const _ t).prodMk (hasDerivAt_id' y)
  have he : deriv (fun r ↦ u r y) t = fderiv ℝ u.uncurry (t, y) (1, 0) :=
    (hd.comp_hasDerivAt (f := fun r ↦ (r, y)) t ht).deriv
  have he' : deriv (u t) y = fderiv ℝ u.uncurry (t, y) (0, 1) :=
    (hd.comp_hasDerivAt (f := fun x ↦ (t, x)) y hx).deriv
  rw [he, he', ← map_smul, ← map_sub]
  simp

private theorem gaussian_path_deriv {t : ℝ} (ht : t < b) (x z : ℝ) :
    HasDerivAt (fun r ↦ (r, x + 2 * √(b - r) * z)) (1, -(z / √(b - t))) t := by
  have hp := sub_pos.mpr ht
  have hd := HasDerivAt.sqrt (f := fun r ↦ b - r) ((hasDerivAt_id' t).const_sub b) hp.ne'
  have he : 2 * (-1 / (2 * √(b - t))) * z = -(z / √(b - t)) := by
    field_simp
  rw [← he]
  exact (hasDerivAt_id' t).prodMk (((hd.const_mul 2).mul_const z).const_add x)

private theorem gaussian_deriv_bound {a t : ℝ} (ha : a < b) (ht : t ≤ a) (z : ℝ)
    {p q : ℂ} (hp : ‖p‖ ≤ B) (hq : ‖q‖ ≤ B) :
    ‖density z • (p - (z / √(b - t)) • q)‖ ≤
      density z * B + density z * |z| * (B / √(b - a)) := by
  have hs := sqrt_pos.2 (sub_pos.mpr ha)
  have he := sqrt_le_sqrt (sub_le_sub_left ht b)
  rw [norm_smul, norm_eq_abs, abs_of_pos (density_pos _)]
  have hm : ‖(z / √(b - t)) • q‖ ≤ |z| / √(b - a) * B := by
    rw [norm_smul, norm_eq_abs, abs_div, abs_of_nonneg (sqrt_nonneg _)]
    exact mul_le_mul (div_le_div_of_nonneg_left (abs_nonneg _) hs he) hq
      (norm_nonneg _) (by positivity)
  exact (mul_le_mul_of_nonneg_left ((norm_sub_le ..).trans (add_le_add hp hm))
    (density_pos z).le).trans_eq (by ring)

/-- Differentiation of the Gaussian average at an interior time. Only the
value of the field at the time of differentiation needs a uniform bound. -/
theorem heatAverage_deriv (hs : s ∈ Ioo 0 b)
    (hu : ∀ t ∈ Ioo 0 b, ∀ x : ℝ, ContDiffAt ℝ 2 u.uncurry (t, x))
    (ht : ∀ t ∈ Ioo 0 b, ∀ x : ℝ, ‖deriv (fun r ↦ u r x) t‖ ≤ B)
    (hx : ∀ t ∈ Ioo 0 b, ∀ x : ℝ, ‖deriv (u t) x‖ ≤ B)
    (hv : ∀ x : ℝ, ‖u s x‖ ≤ B) (x : ℝ) :
    HasDerivAt (fun r ↦ heatAverage (b - r) (u r) x)
      (∫ z : ℝ, density z • (deriv (fun r ↦ u r (x + 2 * √(b - s) * z)) s -
        (z / √(b - s)) • deriv (u s) (x + 2 * √(b - s) * z))) s := by
  obtain ⟨a, hsa, hab⟩ := exists_between hs.2
  let y (t z : ℝ) := x + 2 * √(b - t) * z
  let F (t z : ℝ) := density z • u t (y t z)
  let F' (t z : ℝ) := density z • (deriv (fun r ↦ u r (y t z)) t -
    (z / √(b - t)) • deriv (u t) (y t z))
  have hy (t : ℝ) : Continuous (fun z ↦ (t, y t z)) := by unfold y; fun_prop
  have hd : Continuous density := by unfold density; fun_prop
  have hc (t : ℝ) (h : t ∈ Ioo 0 b) : Continuous (F t) := by
    have hc' : Continuous (fun z ↦ u t (y t z)) :=
      continuous_iff_continuousAt.mpr fun z ↦
        (hu t h (y t z)).continuousAt.comp (f := fun w ↦ (t, y t w)) (hy t).continuousAt
    exact hd.smul hc'
  have hc' : Continuous (F' s) := by
    have he : F' s = fun z ↦ density z •
        fderiv ℝ u.uncurry (s, y s z) (1, -(z / √(b - s))) := by
      funext z
      rw [curve_derivative_eq (hu s hs _)]
    rw [he]
    have hf : Continuous (fun z ↦ fderiv ℝ u.uncurry (s, y s z)) :=
      continuous_iff_continuousAt.mpr fun z ↦
        ((hu s hs (y s z)).continuousAt_fderiv (by norm_num)).comp
          (f := fun w ↦ (s, y s w)) (hy s).continuousAt
    exact hd.smul (hf.clm_apply (show Continuous (fun z : ℝ ↦
      ((1 : ℝ), -(z / √(b - s)))) by fun_prop))
  have hi : Integrable (F s) := by
    refine (density_integrable.mul_const B).mono' (hc s hs).aestronglyMeasurable
      (ae_of_all _ fun z ↦ ?_)
    unfold F
    rw [norm_smul, norm_eq_abs, abs_of_pos (density_pos z)]
    exact mul_le_mul_of_nonneg_left (hv _) (density_pos z).le
  have hm := (density_integrable.mul_const B).add (density_moment.mul_const (B / √(b - a)))
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
    (Ioo_mem_nhds hs.1 hsa) ?_ hi hc'.aestronglyMeasurable ?_ hm ?_).2
  · filter_upwards [Ioo_mem_nhds hs.1 hs.2] with t h using (hc t h).aestronglyMeasurable
  · refine ae_of_all _ fun z t h ↦ ?_
    have h' : t ∈ Ioo 0 b := ⟨h.1, h.2.trans hab⟩
    exact gaussian_deriv_bound hab h.2.le z (ht t h' (y t z)) (hx t h' (y t z))
  · refine ae_of_all _ fun z t h ↦ ?_
    have h' : t ∈ Ioo 0 b := ⟨h.1, h.2.trans hab⟩
    have hd' := ((hu t h' (y t z)).differentiableAt (by norm_num)).hasFDerivAt
    have he := hd'.comp_hasDerivAt t (gaussian_path_deriv h'.2 x z)
    rw [curve_derivative_eq (hu t h' _)] at he
    exact he.const_smul (density z)

end GPAM
