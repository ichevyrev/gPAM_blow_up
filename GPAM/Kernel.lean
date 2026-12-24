module

public import GPAM.HeatBounds
public import GPAM.HolderLimits
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Smooth spatially periodic kernels

The source support is contained in the common time band
`[T − 1 / log 2, T]`. We use time relative to `T` and integrate over one
spatial period. On any compact target interval one can truncate the smooth
remainder in time without changing any of these convolutions there.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Real Set
open scoped ContDiff Topology

namespace GPAM

variable {K u v : ℝ → ℝ → ℝ} {T t x : ℝ}

/-- The entire source band in coordinates relative to the explosion time. -/
def sourceBand : Set (ℝ × ℝ) := Icc (-(log 2)⁻¹) 0 ×ˢ Icc 0 (2 * π)

theorem compact_sourceBand : IsCompact sourceBand := isCompact_Icc.prod isCompact_Icc

theorem truncations_outside_band (F f c : ℝ → ℝ) (N : ℕ)
    (ht : t - T ∉ Icc (-(log 2)⁻¹) 0) (x : ℝ) :
    truncNoise f N T t x = 0 ∧ truncPotential F N T t x = 0 ∧
      truncCounterterm c N T t x = 0 ∧ truncZ F f c N T t x = 0 := by
  have hz (j : ℕ) (hj : j ∈ Finset.Icc 2 N) : modeCoeff 1 j T t = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro h
    obtain ⟨hl, _⟩ := tsupport_modeCoeff_subset zero_lt_one (Finset.mem_Icc.mp hj).1 T h
    have hu := (modeCoeff_support_bounds zero_lt_one (Finset.mem_Icc.mp hj).1 h).1
    have hj' : (2 : ℝ) ≤ j := by exact_mod_cast (Finset.mem_Icc.mp hj).1
    have he : log 2 ≤ log ((2 : ℝ) ^ j) - log 2 := by
      rw [log_pow]
      nlinarith [log_pos one_lt_two]
    exact ht ⟨by linarith [inv_anti₀ (log_pos one_lt_two) he], by linarith⟩
  unfold truncNoise noiseTerm truncPotential truncCounterterm waves truncZ zTerm
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply Finset.sum_eq_zero <;> intro j hj <;> simp [hz j hj]

/-- The spatially periodized smooth remainder restricted to a compact time band. -/
structure BandKernel (K : ℝ → ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ K.uncurry
  periodic : ∀ t, Function.Periodic (K t) (2 * π)
  band : ∃ R : ℝ, ∀ t, R < |t| → K t = 0

def kernelDt (K : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ := deriv (fun s ↦ K s x) t

def kernelDx (K : ℝ → ℝ → ℝ) (t : ℝ) : ℝ → ℝ := deriv (K t)

theorem periodic_real_deriv {f : ℝ → ℝ} (hf : Function.Periodic f (2 * π)) :
    Function.Periodic (deriv f) (2 * π) := by
  intro t
  rw [← deriv_comp_add_const, show (fun x ↦ f (x + 2 * π)) = f from funext hf]

namespace BandKernel

variable (h : BandKernel K)
include h

theorem dt : BandKernel (kernelDt K) := by
  refine ⟨?_, ?_, ?_⟩
  · have he : (kernelDt K).uncurry =
        fun p ↦ fderiv ℝ K.uncurry p (1, 0) := by
      funext p
      have hd := (h.smooth.differentiable (by simp) p).hasFDerivAt
      have he : HasDerivAt (fun t ↦ (t, p.2)) (1, 0) p.1 :=
        (hasDerivAt_id' p.1).prodMk (hasDerivAt_const _ p.2)
      exact (hd.comp_hasDerivAt p.1 he).deriv
    rw [he]
    exact (h.smooth.fderiv_right (by simp)).clm_apply contDiff_const
  · intro t x
    simp only [kernelDt, h.periodic _ x]
  · obtain ⟨R, hR⟩ := h.band
    refine ⟨R, fun t ht ↦ funext fun x ↦ ?_⟩
    have he : (fun s ↦ K s x) =ᶠ[𝓝 t] (fun _ ↦ 0) := by
      filter_upwards [continuous_abs.continuousAt.eventually (lt_mem_nhds ht)] with s hs
      simp [hR s hs]
    exact he.deriv_eq.trans (deriv_const _ _)

theorem dx : BandKernel (kernelDx K) := by
  refine ⟨?_, fun t ↦ periodic_real_deriv (h.periodic t), ?_⟩
  · have he : (kernelDx K).uncurry =
        fun p ↦ fderiv ℝ K.uncurry p (0, 1) := by
      funext p
      have hd := (h.smooth.differentiable (by simp) p).hasFDerivAt
      have he : HasDerivAt (fun x ↦ (p.1, x)) (0, 1) p.2 :=
        (hasDerivAt_const _ p.1).prodMk (hasDerivAt_id' p.2)
      exact (hd.comp_hasDerivAt p.2 he).deriv
    rw [he]
    exact (h.smooth.fderiv_right (by simp)).clm_apply contDiff_const
  · obtain ⟨R, hR⟩ := h.band
    refine ⟨R, fun t ht ↦ ?_⟩
    simp [kernelDx, hR t ht]

theorem bounded : ∃ C : ℝ, 0 < C ∧ ∀ t x, |K t x| ≤ C := by
  obtain ⟨R, hR⟩ := h.band
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc
    (s := Icc (-R) R) (t := Icc 0 (2 * π))).exists_bound_of_continuousOn
      h.smooth.continuous.continuousOn
  refine ⟨max C 1, zero_lt_one.trans_le (le_max_right ..), fun t x ↦ ?_⟩
  rcases le_or_gt |t| R with ht | ht
  · obtain ⟨y, hy, he⟩ := (h.periodic t).exists_mem_Ico₀ two_pi_pos x
    rw [he]
    exact (hC (t, y) ⟨abs_le.mp ht, Ico_subset_Icc_self hy⟩).trans (le_max_left ..)
  · simp [hR t ht]

theorem time (x : ℝ) : ContDiff ℝ ∞ (fun t ↦ K t x) :=
  h.smooth.comp (contDiff_id.prodMk contDiff_const)

theorem space (t : ℝ) : ContDiff ℝ ∞ (K t) :=
  h.smooth.comp (contDiff_const.prodMk contDiff_id)

end BandKernel

/-- Smooth convolution on the source band with one full period in space. -/
def kernelConv (K u : ℝ → ℝ → ℝ) (T t x : ℝ) : ℝ :=
  ∫ p in sourceBand, K (t - (T + p.1)) (x - p.2) * u (T + p.1) p.2

private theorem kernel_integrand_continuous (hK : Continuous K.uncurry) (hu : Continuous u.uncurry)
    (T t x : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ K (t - (T + p.1)) (x - p.2) * u (T + p.1) p.2) :=
  (hK.comp (show Continuous (fun p : ℝ × ℝ ↦ (t - (T + p.1), x - p.2)) by fun_prop)).mul
    (hu.comp (show Continuous (fun p : ℝ × ℝ ↦ (T + p.1, p.2)) by fun_prop))

theorem continuous_kernelConv (hK : Continuous K.uncurry) (hu : Continuous u.uncurry)
    (T : ℝ) : Continuous (kernelConv K u T).uncurry := by
  apply continuous_parametric_integral_of_continuous _ compact_sourceBand
  exact (hK.comp (show Continuous (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦
    (p.1.1 - (T + p.2.1), p.1.2 - p.2.2)) by fun_prop)).mul
      (hu.comp (show Continuous (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦
        (T + p.2.1, p.2.2)) by fun_prop))

theorem kernelConv_sub (hK : Continuous K.uncurry) (hu : Continuous u.uncurry)
    (hv : Continuous v.uncurry) (T : ℝ) :
    kernelConv K (u - v) T = kernelConv K u T - kernelConv K v T := by
  funext t x
  simp only [kernelConv, Pi.sub_apply, mul_sub]
  exact integral_sub ((kernel_integrand_continuous hK hu T t x).continuousOn.integrableOn_compact
    compact_sourceBand) ((kernel_integrand_continuous hK hv T t x).continuousOn.integrableOn_compact
    compact_sourceBand)

theorem kernelConv_periodic (hK : ∀ t, Function.Periodic (K t) (2 * π)) (u : ℝ → ℝ → ℝ)
    (T t : ℝ) : Function.Periodic (kernelConv K u T t) (2 * π) := by
  intro x
  simp only [kernelConv, add_sub_right_comm x (2 * π), hK _ _]

namespace BandKernel

variable (h : BandKernel K)
include h

private theorem conv_deriv {L : ℝ → ℝ → ℝ} (hL : BandKernel L) (hu : Continuous u.uncurry)
    (T : ℝ) (a b : ℝ → ℝ)
    (hd : ∀ r y z, HasDerivAt (fun w ↦ K (a w - r) (b w - y)) (L (a z - r) (b z - y)) z)
    (z : ℝ) : HasDerivAt (fun w ↦ kernelConv K u T (a w) (b w))
      (kernelConv L u T (a z) (b z)) z := by
  obtain ⟨C, _, hc⟩ := hL.bounded
  have hi : IntegrableOn (fun p : ℝ × ℝ ↦ C * |u (T + p.1) p.2|) sourceBand :=
    (continuous_const.mul (hu.comp (show Continuous (fun p : ℝ × ℝ ↦ (T + p.1, p.2))
      by fun_prop)).abs).continuousOn.integrableOn_compact compact_sourceBand
  have hk (w : ℝ) := kernel_integrand_continuous h.smooth.continuous hu T (a w) (b w)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun w (p : ℝ × ℝ) ↦ K (a w - (T + p.1)) (b w - p.2) * u (T + p.1) p.2)
    (F' := fun w (p : ℝ × ℝ) ↦ L (a w - (T + p.1)) (b w - p.2) * u (T + p.1) p.2)
    (s := univ) (x₀ := z) univ_mem (Eventually.of_forall fun w ↦ (hk w).aestronglyMeasurable)
    ((hk z).continuousOn.integrableOn_compact compact_sourceBand)
    (kernel_integrand_continuous hL.smooth.continuous hu T (a z) (b z)).aestronglyMeasurable
    ?_ hi ?_).2
  · refine ae_of_all _ fun p w _ ↦ ?_
    rw [norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hc _ _) (abs_nonneg _)
  · exact ae_of_all _ fun p w _ ↦ (hd _ _ w).mul_const _

theorem conv_dt (hu : Continuous u.uncurry) (T t x : ℝ) :
    HasDerivAt (fun s ↦ kernelConv K u T s x) (kernelConv (kernelDt K) u T t x) t := by
  refine h.conv_deriv h.dt hu T id (fun _ ↦ x) (fun r y z ↦ ?_) t
  have hd := ((h.time (x - y)).differentiable (by simp) (z - r)).hasDerivAt
  simpa only [Function.comp_def, mul_one] using! hd.comp z ((hasDerivAt_id' z).sub_const r)

theorem conv_dx (hu : Continuous u.uncurry) (T t x : ℝ) :
    HasDerivAt (kernelConv K u T t) (kernelConv (kernelDx K) u T t x) x := by
  refine h.conv_deriv h.dx hu T (fun _ ↦ t) id (fun r y z ↦ ?_) x
  have hd := ((h.space (t - r)).differentiable (by simp) (z - y)).hasDerivAt
  simpa only [Function.comp_def, mul_one] using! hd.comp z ((hasDerivAt_id' z).sub_const y)

theorem conv_dx_eq (hu : Continuous u.uncurry) (T t : ℝ) :
    deriv (kernelConv K u T t) = kernelConv (kernelDx K) u T t :=
  funext fun x ↦ (h.conv_dx hu T t x).deriv

theorem conv_space (hu : Continuous u.uncurry) (T t : ℝ) : ContDiff ℝ 2 (kernelConv K u T t) := by
  rw [show (2 : ℕ∞ω) = 1 + 1 by norm_num, contDiff_succ_iff_deriv, h.conv_dx_eq hu,
    contDiff_one_iff_deriv, h.dx.conv_dx_eq hu]
  exact ⟨fun x ↦ (h.conv_dx hu T t x).differentiableAt, by simp,
    fun x ↦ (h.dx.conv_dx hu T t x).differentiableAt,
    (continuous_kernelConv h.dx.dx.smooth.continuous hu T).comp
      (continuous_const.prodMk continuous_id)⟩

theorem conv_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {u : ℝ → ℝ → ℝ} {M : ℝ}, 0 < M →
      (∀ t x, |u t x| ≤ M) → ∀ T t x, |kernelConv K u T t x| ≤ C * M := by
  obtain ⟨B, hB, hb⟩ := h.bounded
  refine ⟨1 + B * volume.real sourceBand, by positivity, ?_⟩
  intro u M hM hu T t x
  rw [← norm_eq_abs, kernelConv]
  have hi := norm_setIntegral_le_of_norm_le_const
    (μ := volume) (C := B * M)
    (f := fun p : ℝ × ℝ ↦ K (t - (T + p.1)) (x - p.2) * u (T + p.1) p.2)
    compact_sourceBand.measure_lt_top
  refine (hi (fun p _ ↦ ?_)).trans ?_
  · rw [norm_eq_abs, abs_mul]
    exact mul_le_mul (hb _ _) (hu _ _) (abs_nonneg _) hB.le
  · rw [mul_right_comm B, add_mul, one_mul]
    exact le_add_of_nonneg_left hM.le

/-- Uniform operator bound from the sup norm of the source to the derivatives
used to test the second level. The constant does not depend on the terminal time. -/
theorem conv_bounds :
    ∃ C : ℝ, 0 < C ∧ ∀ {u : ℝ → ℝ → ℝ} {M : ℝ}, 0 < M → Continuous u.uncurry →
      (∀ t x, |u t x| ≤ M) → ∀ T, DerivativeBound (kernelConv K u T) (C * M) ∧
        ∀ t x, |kernelConv K u T t x| ≤ C * M := by
  obtain ⟨A, hA, ha⟩ := h.conv_bound
  obtain ⟨B, hB, hb⟩ := h.dt.conv_bound
  obtain ⟨C, hC, hc⟩ := h.dx.conv_bound
  obtain ⟨D, hD, hd⟩ := h.dx.dx.conv_bound
  refine ⟨A + B + C + D, by positivity, ?_⟩
  intro u M hM hu hm T
  refine ⟨⟨continuous_kernelConv h.smooth.continuous hu T,
    fun x t ↦ (h.conv_dt hu T t x).differentiableAt, h.conv_space hu T,
    ?_, ?_, ?_⟩, ?_⟩
  · intro t x
    rw [(h.conv_dt hu T t x).deriv]
    exact (hb hM hm T t x).trans (mul_le_mul_of_nonneg_right (by linarith) hM.le)
  · intro t x
    rw [h.conv_dx_eq hu]
    exact (hc hM hm T t x).trans (mul_le_mul_of_nonneg_right (by linarith) hM.le)
  · intro t x
    rw [h.conv_dx_eq hu, h.dx.conv_dx_eq hu]
    exact (hd hM hm T t x).trans (mul_le_mul_of_nonneg_right (by linarith) hM.le)
  · exact fun t x ↦ (ha hM hm T t x).trans (mul_le_mul_of_nonneg_right (by linarith) hM.le)

end BandKernel

private theorem periodic_ibp {u v : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (pu : Function.Periodic u (2 * π)) (pv : Function.Periodic v (2 * π)) (x : ℝ) :
    (∫ y in Icc (0 : ℝ) (2 * π), u (x - y) * deriv v y) =
      ∫ y in Icc (0 : ℝ) (2 * π), deriv u (x - y) * v y := by
  have hu' : ContDiff ℝ ∞ (fun y ↦ u (x - y)) := hu.comp (contDiff_const.sub contDiff_id)
  obtain ⟨du, cu⟩ := contDiff_infty_iff_deriv.mp hu'
  obtain ⟨dv, cv⟩ := contDiff_infty_iff_deriv.mp hv
  have he : v (2 * π) = v 0 := by simpa only [zero_add] using pv 0
  have hi := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun y _ ↦ (du y).hasDerivAt) (fun y _ ↦ (dv y).hasDerivAt)
    (cu.continuous.intervalIntegrable 0 (2 * π)) (cv.continuous.intervalIntegrable 0 (2 * π))
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le two_pi_pos.le,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le two_pi_pos.le, hi]
  simp only [deriv_comp_const_sub, neg_mul, intervalIntegral.integral_neg, pu.sub_eq x,
    he, sub_zero, sub_self, zero_sub, neg_neg]

theorem kernelConv_eq_iterated (hK : Continuous K.uncurry) (hu : Continuous u.uncurry)
    (T t x : ℝ) :
    kernelConv K u T t x = ∫ s in Icc (-(log 2)⁻¹) 0, ∫ y in Icc (0 : ℝ) (2 * π),
      K (t - (T + s)) (x - y) * u (T + s) y := by
  rw [kernelConv, Measure.volume_eq_prod]
  exact setIntegral_prod _ ((kernel_integrand_continuous hK hu T t x).continuousOn.integrableOn_compact
    compact_sourceBand)

namespace RealBump

variable {F f c : ℝ → ℝ} (h : RealBump F f c)
include h

/-- Two integrations by parts move the spatial derivatives onto the kernel.
Periodicity cancels both boundary terms. -/
theorem kernelConv_noise (hK : BandKernel K) (N : ℕ) (T : ℝ) :
    kernelConv K (truncNoise f N T) T =
      -kernelConv (kernelDx (kernelDx K)) (truncPotential F N T) T := by
  funext t x
  rw [Pi.neg_apply, Pi.neg_apply, kernelConv_eq_iterated hK.smooth.continuous
    (h.smooth_truncNoise N T).continuous, kernelConv_eq_iterated hK.dx.dx.smooth.continuous
    (h.smooth_truncPotential N T).continuous, ← integral_neg]
  congr 1
  funext s
  have hw : ContDiff ℝ ∞ (truncPotential F N T (T + s)) :=
    (h.smooth_truncPotential N T).comp (contDiff_const.prodMk contDiff_id)
  have pw := truncPotential_periodic F N T (T + s)
  simp only [h.truncNoise_eq, mul_neg, integral_neg]
  rw [periodic_ibp (hK.space _) (contDiff_infty_iff_deriv.mp hw).2 (hK.periodic _)
    (periodic_real_deriv pw)]
  exact congrArg Neg.neg (periodic_ibp (hK.dx.space (t - (T + s))) hw (hK.dx.periodic _) pw x)

end RealBump

end GPAM
