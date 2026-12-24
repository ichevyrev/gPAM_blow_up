module

public import GPAM.WaveBasic
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! # Smooth convolution of compact-time periodic fields

We integrate over the full time axis and one spatial period. Differentiating
on the kernel side and interchanging the factors transfers the heat operator.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Real Set
open scoped ContDiff

namespace GPAM.Six.Osc
open Negative

variable {K u v : Field}

private abbrev strip : Set (ℝ × ℝ) := (univ : Set ℝ) ×ˢ Icc 0 (2 * π)

private theorem strip_integrable (hu : BandKernel u) :
    IntegrableOn u.uncurry strip := by
  obtain ⟨R, hR⟩ := hu.band
  refine IntegrableOn.of_inter_support (MeasurableSet.univ.prod measurableSet_Icc)
    ((hu.smooth.continuous.continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc (s := Icc (-R) R) (t := Icc 0 (2 * π)))).mono_set
        (fun p hp ↦ ⟨abs_le.mp (le_of_not_gt fun h ↦ hp.2 ?_), hp.1.2⟩))
  exact congrFun (hR _ h) _

private theorem conv_integrable (hK : BandKernel K) (hu : BandKernel u) (t x : ℝ) :
    IntegrableOn (fun p : ℝ × ℝ ↦ K (t - p.1) (x - p.2) * u p.1 p.2) strip := by
  obtain ⟨C, _, hc⟩ := hK.bounded
  exact (strip_integrable hu).bdd_mul
    (hK.smooth.continuous.comp
      ((continuous_const (y := (t, x))).sub continuous_id)).aestronglyMeasurable
    (ae_of_all _ fun p ↦ hc (t - p.1) (x - p.2))

private theorem conv_continuous (hK : BandKernel K) (hu : BandKernel u) :
    Continuous (conv K u).uncurry := by
  obtain ⟨C, _, hc⟩ := hK.bounded
  refine continuous_of_dominated
    (F := fun z p : ℝ × ℝ ↦ K (z.1 - p.1) (z.2 - p.2) * u p.1 p.2)
    (fun z ↦ (conv_integrable hK hu z.1 z.2).aestronglyMeasurable)
    (fun z ↦ ae_of_all _ fun p ↦ ?_) ((strip_integrable hu).abs.const_mul C)
    (ae_of_all _ fun p ↦ (hK.smooth.continuous.comp
      (continuous_id.sub (continuous_const (y := p)))).mul continuous_const)
  simpa only [norm_eq_abs, abs_mul] using!
    mul_le_mul_of_nonneg_right (hc (z.1 - p.1) (z.2 - p.2)) (abs_nonneg (u p.1 p.2))

private theorem conv_deriv (hK : BandKernel K) {L : Field} (hL : BandKernel L) (hu : BandKernel u)
    (a b : ℝ → ℝ)
    (hd : ∀ r y z, HasDerivAt (fun w ↦ K (a w - r) (b w - y)) (L (a z - r) (b z - y)) z)
    (z : ℝ) : HasDerivAt (fun w ↦ conv K u (a w) (b w)) (conv L u (a z) (b z)) z := by
  obtain ⟨C, _, hc⟩ := hL.bounded
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun w (p : ℝ × ℝ) ↦ K (a w - p.1) (b w - p.2) * u p.1 p.2)
    (F' := fun w (p : ℝ × ℝ) ↦ L (a w - p.1) (b w - p.2) * u p.1 p.2)
    (s := univ) (x₀ := z) univ_mem (Eventually.of_forall fun w ↦
      (conv_integrable hK hu (a w) (b w)).aestronglyMeasurable)
    (conv_integrable hK hu (a z) (b z))
    (conv_integrable hL hu (a z) (b z)).aestronglyMeasurable
    (ae_of_all _ fun p w _ ↦ ?_) ((strip_integrable hu).abs.const_mul C)
    (ae_of_all _ fun _ w _ ↦ (hd _ _ w).mul_const _)).2
  simpa only [norm_eq_abs, abs_mul] using!
    mul_le_mul_of_nonneg_right (hc (a w - p.1) (b w - p.2)) (abs_nonneg (u p.1 p.2))

theorem conv_dt (hK : BandKernel K) (hu : BandKernel u) (t x : ℝ) :
    HasDerivAt (fun s ↦ conv K u s x) (conv (kernelDt K) u t x) t := by
  refine conv_deriv hK hK.dt hu id (fun _ ↦ x) (fun r y z ↦ ?_) t
  simpa only [Function.comp_def, mul_one] using!
    ((hK.time (x - y)).differentiable (by simp) (z - r)).hasDerivAt.comp z
      ((hasDerivAt_id' z).sub_const r)

private theorem conv_dx (hK : BandKernel K) (hu : BandKernel u) (t x : ℝ) :
    HasDerivAt (conv K u t) (conv (kernelDx K) u t x) x := by
  refine conv_deriv hK hK.dx hu (fun _ ↦ t) id (fun r y z ↦ ?_) x
  simpa only [Function.comp_def, mul_one] using!
    ((hK.space (t - r)).differentiable (by simp) (z - y)).hasDerivAt.comp z
      ((hasDerivAt_id' z).sub_const y)

theorem conv_dx_eq (hK : BandKernel K) (hu : BandKernel u) (t : ℝ) :
    deriv (conv K u t) = conv (kernelDx K) u t :=
  funext fun x ↦ (conv_dx hK hu t x).deriv

private def dt : ℝ →L[ℝ] (ℝ × ℝ →L[ℝ] ℝ) :=
  ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) ℝ (ContinuousLinearMap.fst ℝ ℝ ℝ)

private def dx : ℝ →L[ℝ] (ℝ × ℝ →L[ℝ] ℝ) :=
  ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) ℝ (ContinuousLinearMap.snd ℝ ℝ ℝ)

private theorem conv_joint (hK : BandKernel K) (hu : BandKernel u) (z : ℝ × ℝ) :
    HasFDerivAt (conv K u).uncurry
      (dt (conv (kernelDt K) u z.1 z.2) + dx (conv (kernelDx K) u z.1 z.2)) z :=
  (hasStrictFDerivAt_uncurry_coprod (f := conv K u) (u := z)
    (f₁ := fun t x ↦ ContinuousLinearMap.toSpanSingleton ℝ (conv (kernelDt K) u t x))
    (f₂ := fun t x ↦ ContinuousLinearMap.toSpanSingleton ℝ (conv (kernelDx K) u t x))
    (Eventually.of_forall fun p ↦ (conv_dt hK hu p.1 p.2).hasFDerivAt)
    (Eventually.of_forall fun p ↦ (conv_dx hK hu p.1 p.2).hasFDerivAt)
    ((ContinuousLinearMap.toSpanSingletonLIE ℝ ℝ).continuous.comp
      (conv_continuous hK.dt hu)).continuousAt
    ((ContinuousLinearMap.toSpanSingletonLIE ℝ ℝ).continuous.comp
      (conv_continuous hK.dx hu)).continuousAt).hasFDerivAt

private theorem conv_smooth (hK : BandKernel K) (hu : BandKernel u) :
    ContDiff ℝ ∞ (conv K u).uncurry := by
  refine contDiff_infty.mpr fun n ↦ ?_
  induction n generalizing K with
  | zero => simpa only [Nat.cast_zero, contDiff_zero] using conv_continuous hK hu
  | succ n ih =>
    have hd : fderiv ℝ (conv K u).uncurry =
        dt ∘ (conv (kernelDt K) u).uncurry + dx ∘ (conv (kernelDx K) u).uncurry :=
      funext fun z ↦ (conv_joint hK hu z).fderiv
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv, hd]
    exact ⟨fun z ↦ (conv_joint hK hu z).differentiableAt, by simp,
      (dt.contDiff.comp (ih hK.dt)).add (dx.contDiff.comp (ih hK.dx))⟩

/-- Smoothness, periodicity and compact time support are preserved by convolution. -/
theorem conv_band (hK : BandKernel K) (hu : BandKernel u) : BandKernel (conv K u) := by
  refine ⟨conv_smooth hK hu, fun t x ↦ ?_, ?_⟩
  · simp only [conv, add_sub_right_comm x (2 * π), hK.periodic _ _]
  obtain ⟨R, hR⟩ := hK.band
  obtain ⟨S, hS⟩ := hu.band
  refine ⟨R + S, fun t ht ↦ funext fun x ↦
    setIntegral_eq_zero_of_forall_eq_zero fun p _ ↦ ?_⟩
  rcases le_or_gt |p.1| S with hp | hp
  · simp [hR (t - p.1) (by linarith [abs_sub_abs_le_abs_sub t p.1])]
  · simp [hS p.1 hp]

theorem conv_add (hK : BandKernel K) (hu : BandKernel u) (hv : BandKernel v) :
    conv K (u + v) = conv K u + conv K v := by
  funext t x
  simpa only [conv, Pi.add_apply, mul_add] using!
    integral_add (conv_integrable hK hu t x) (conv_integrable hK hv t x)

private theorem conv_iterated (hK : BandKernel K) (hu : BandKernel u) (t x : ℝ) :
    conv K u t x = ∫ s, ∫ y in Icc (0 : ℝ) (2 * π), K (t - s) (x - y) * u s y := by
  simpa only [conv, strip, setIntegral_univ, Measure.volume_eq_prod] using!
    setIntegral_prod (fun p : ℝ × ℝ ↦ K (t - p.1) (x - p.2) * u p.1 p.2)
      (s := (univ : Set ℝ)) (t := Icc 0 (2 * π)) (μ := volume) (ν := volume)
      (by rw [← Measure.volume_eq_prod]; exact conv_integrable hK hu t x)

private theorem reflect_period {f : ℝ → ℝ} (hf : Function.Periodic f (2 * π)) (x : ℝ) :
    (∫ y in Icc (0 : ℝ) (2 * π), f (x - y)) = ∫ y in Icc (0 : ℝ) (2 * π), f y := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le two_pi_pos.le,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le two_pi_pos.le,
    intervalIntegral.integral_comp_sub_left]
  simpa only [sub_zero, sub_add_cancel, zero_add] using hf.intervalIntegral_add_eq (x - 2 * π) 0

private theorem conv_comm (hK : BandKernel K) (hu : BandKernel u) :
    conv K u = conv u K := by
  funext t x
  rw [conv_iterated hK hu, conv_iterated hu hK, ← integral_sub_left_eq_self _ volume t]
  refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
  have hp : Function.Periodic (fun y ↦ u (t - s) (x - y) * K s y) (2 * π) := fun y ↦ by
    simp only [sub_add_eq_sub_sub, (hu.periodic _).sub_eq, hK.periodic _ y]
  simpa only [sub_sub_cancel, mul_comm] using reflect_period hp x

private theorem heat_conv (hK : BandKernel K) (hu : BandKernel u) :
    scalarHeat (conv K u) = conv (scalarHeat K) u := by
  funext t x
  rw [scalarHeat, (conv_dt hK hu t x).deriv, conv_dx_eq hK hu, conv_dx_eq hK.dx hu]
  simpa only [conv, scalarHeat, sub_mul, kernelDt, kernelDx] using!
    (integral_sub (conv_integrable hK.dt hu t x) (conv_integrable hK.dx.dx hu t x)).symm

/-- Move the heat operator from the compact-time source to the smooth kernel. -/
theorem conv_heat (hK : BandKernel K) (hu : BandKernel u) :
    conv K (scalarHeat u) = conv (scalarHeat K) u := by
  rw [conv_comm hK hu.heat, ← heat_conv hu hK, conv_comm hu hK, heat_conv hK hu]

/-- On sources supported in the explosion-time band this agrees with the fixed-band
convolution used for all finite truncations. -/
theorem conv_eq_kernelConv (hK : BandKernel K) (hu : BandKernel u) {T : ℝ}
    (h : ∀ t, t - T ∉ Icc (-(log 2)⁻¹) 0 → ∀ x, u t x = 0) :
    conv K u = kernelConv K u T := by
  funext t x
  rw [conv_iterated hK hu, kernelConv_eq_iterated hK.smooth.continuous hu.smooth.continuous,
    ← integral_add_left_eq_self _ T]
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs ↦ ?_).symm
  simp [h (T + s) (by simpa only [add_sub_cancel_left] using hs)]

private theorem conv_bound (hK : BandKernel K) :
    ∃ B : ℝ, 0 < B ∧ ∀ {u : Field} {ε : ℝ}, BandKernel u → 0 < ε →
      (∀ t x, |u t x| ≤ ε) → ∀ t x, |conv K u t x| ≤ B * ε := by
  refine ⟨1 + ∫ p in strip, |K p.1 p.2|, by positivity, ?_⟩
  intro u ε hu hε hm t x
  rw [conv_comm hK hu, ← norm_eq_abs, conv, add_mul, one_mul, mul_comm _ ε,
    ← integral_const_mul]
  refine (norm_integral_le_of_norm_le ((strip_integrable hK).abs.const_mul ε)
    (ae_of_all _ fun p ↦ ?_)).trans (le_add_of_nonneg_left hε.le)
  simpa only [norm_eq_abs, abs_mul] using!
    mul_le_mul_of_nonneg_right (hm (t - p.1) (x - p.2)) (abs_nonneg (K p.1 p.2))

/-- Uniform control of the convolution and its parabolic derivatives in terms of
the source supremum, independently of the size of the source's time support. -/
theorem conv_bounds (hK : BandKernel K) :
    ∃ B : ℝ, 0 < B ∧ ∀ {u : Field} {ε : ℝ}, BandKernel u → 0 < ε →
      (∀ t x, |u t x| ≤ ε) →
        DerivativeBound (conv K u) (B * ε) ∧ ∀ t x, |conv K u t x| ≤ B * ε := by
  obtain ⟨A, hA, ha⟩ := conv_bound hK
  obtain ⟨B, hB, hb⟩ := conv_bound hK.dt
  obtain ⟨C, hC, hc⟩ := conv_bound hK.dx
  obtain ⟨D, hD, hd⟩ := conv_bound hK.dx.dx
  refine ⟨A + B + C + D, by positivity, ?_⟩
  intro u ε hu hε hm
  refine ⟨⟨conv_continuous hK hu, fun x t ↦ (conv_dt hK hu t x).differentiableAt,
    fun t ↦ ((conv_band hK hu).space t).of_le (by simp),
    fun t x ↦ ?_, fun t x ↦ ?_, fun t x ↦ ?_⟩,
    fun t x ↦ (ha hu hε hm t x).trans (mul_le_mul_of_nonneg_right (by linarith) hε.le)⟩
  · simpa only [(conv_dt hK hu t x).deriv] using
      (hb hu hε hm t x).trans
        (mul_le_mul_of_nonneg_right (show B ≤ A + B + C + D by linarith) hε.le)
  · simpa only [conv_dx_eq hK hu] using
      (hc hu hε hm t x).trans
        (mul_le_mul_of_nonneg_right (show C ≤ A + B + C + D by linarith) hε.le)
  · simpa only [conv_dx_eq hK hu, conv_dx_eq hK.dx hu] using
      (hd hu hε hm t x).trans
        (mul_le_mul_of_nonneg_right (show D ≤ A + B + C + D by linarith) hε.le)

end GPAM.Six.Osc
