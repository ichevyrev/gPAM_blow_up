module

public import GPAM.GaussianDerivative
public import GPAM.GaussianParts
public import GPAM.HeatCylinder

/-!
# Duhamel's formula on the circle

For fixed final time b, differentiate P(b−s)u(s) in the interior.
The Gaussian integration by parts supplies the spatial Laplacian.
Continuity suffices at both endpoints of the time integral.
-/

public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ContDiff
namespace GPAM
open Cylinder

private theorem density_spatial_integrable {v : ℝ → ℂ} {B h : ℝ}
    (hv : ContDiff ℝ 2 v) (hd : ∀ x, ‖deriv v x‖ ≤ B) (x : ℝ) :
    Integrable (fun z : ℝ => density z • ((z / √h) • deriv v (x + 2 * √h * z))) := by
  have hc : Continuous (deriv v) := hv.continuous_deriv (by norm_num)
  have he : Continuous (fun z : ℝ => density z • ((z / √h) • deriv v (x + 2 * √h * z))) :=
    density_continuous.smul ((continuous_id.div_const _).smul (hc.comp (by fun_prop :
      Continuous (fun z => x + 2 * √h * z))))
  refine (density_moment.mul_const (B / √h)).mono' he.aestronglyMeasurable
    (Eventually.of_forall fun z => ?_)
  rw [norm_density_smul, norm_smul, norm_eq_abs, abs_div, abs_of_nonneg (sqrt_nonneg _)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hd _) (by positivity))
    (density_pos _).le).trans_eq ?_
  ring

variable {u : ℝ → ℝ → ℂ} {T b s : ℝ}

theorem backward_deriv (hu : ContDiffOn ℝ ∞ u.uncurry {p | p.1 < T})
    (hp : ∀ t, Function.Periodic (u t) (2 * π))
    (hb : b < T) (hs : s ∈ Ioo 0 b) (x : ℝ) :
    HasDerivAt (fun r => heatAverage (b-r) (u r) x) (heatAverage (b-s) (heat u s) x) s := by
  have h₂ (t : ℝ) (ht : t ∈ Ioo 0 b) (y : ℝ) :
      ContDiffAt ℝ 2 u.uncurry (t,y) :=
    (hu.contDiffAt ((isOpen_lt continuous_fst continuous_const).mem_nhds
      (ht.2.trans hb))).of_le (by simp)
  have hv : ContDiff ℝ 2 (u s) := by
    apply contDiff_iff_contDiffAt.mpr
    intro y
    exact (h₂ s hs y).comp y (contDiffAt_const.prodMk contDiffAt_id)
  obtain ⟨B,_,hB⟩ := estimates hu hp hb
  have hc : Continuous (dt u s) :=
    (time_continuous hu).comp_continuous (continuous_const.prodMk continuous_id)
      (fun _ => hs.2.trans hb)
  have h₀ := hB s (Ioo_subset_Icc_self hs)
  have h₁ : ∀ x, ‖deriv (u s) x‖ ≤ B := fun x => (h₀ x).2.2.1
  have h₃ : ∀ x, ‖deriv (deriv (u s)) x‖ ≤ B := fun x => (h₀ x).2.2.2
  have hd := heatAverage_deriv hs h₂
    (fun t ht y => (hB t (Ioo_subset_Icc_self ht) y).2.1)
    (fun t ht y => (hB t (Ioo_subset_Icc_self ht) y).2.2.1)
    (fun y => (h₀ y).1) x
  have ha := heatAverage_integrable hc (time_periodic hp s) (b-s) x
  have hd₂ := heatAverage_integrable ((show ContDiff ℝ 1 (deriv (u s)) from hv.deriv').continuous_deriv
    le_rfl) (space_periodic (space_periodic hp) s) (b-s) x
  apply hd.congr_deriv
  unfold heatAverage heat
  simp only [smul_sub]
  unfold dt at ha
  rw [integral_sub ha (density_spatial_integrable (h := b-s) hv h₁ x), integral_sub ha hd₂,
    density_parts (sub_pos.mpr hs.2) hv h₁ h₃]
  rfl

/-- Smooth periodic solutions satisfy the integral equation with their
own classical heat operator as source. -/
theorem smooth_mild (hu : ContDiffOn ℝ ∞ u.uncurry {p | p.1 < T})
    (hp : ∀ t, Function.Periodic (u t) (2 * π)) :
    Mild u T (u 0) (heat u) := by
  refine ⟨hu.continuousOn.mono (fun _ h => h.2), fun t _ => hp t, ?_⟩
  intro b hb x
  have ha : {p : ℝ × ℝ | p.1 ∈ Icc 0 b} ⊆ {p | p.1 < T} := fun _ h => h.2.trans_lt hb.2
  have hc : ContinuousOn (heat u).uncurry {p | p.1 ∈ Icc 0 b} :=
    ((time_continuous hu).sub (space_smooth (space_smooth hu)).continuousOn).mono ha
  have hper (s : ℝ) (_ : s ∈ Icc 0 b) : Function.Periodic (heat u s) (2 * π) :=
    (time_periodic hp s).sub (space_periodic (space_periodic hp) s)
  have hi := heatAverage_continuous hc hper x
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hb.1
    (heatAverage_continuous (hu.continuousOn.mono ha) (fun s _ => hp s) x)
    (fun s hs => backward_deriv hu hp hb.2 hs x)
    (hi.intervalIntegrable_of_Icc hb.1)
  rw [he, sub_self, heatAverage_zero, sub_zero, add_sub_cancel]

end GPAM
