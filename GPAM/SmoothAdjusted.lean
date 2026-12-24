module

public import GPAM.CommonPast
public import GPAM.SmoothPotential
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! # Smoothness after localization

Convolution with the smooth part of the heat kernel preserves joint smoothness
because the source is integrated over a fixed compact band. -/

@[expose] public section
noncomputable section

open MeasureTheory Filter Metric
open scoped ContDiff Topology

namespace GPAM

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : ℝ × ℝ → E} {u : ℝ × ℝ → ℝ} {a : ℝ × ℝ → ℝ × ℝ}

private theorem conv_fderiv (hK : ContDiff ℝ ∞ K) (hu : Continuous u) (ha : Continuous a)
    (z : ℝ × ℝ) :
    HasFDerivAt (fun w => ∫ p in sourceBand, u p • K (w - a p))
      (∫ p in sourceBand, u p • fderiv ℝ K (z - a p)) z := by
  have hd := hK.continuous_fderiv (by simp)
  have he : Continuous (fun q : (ℝ × ℝ) × (ℝ × ℝ) =>
      u q.2 • fderiv ℝ K (q.1 - a q.2)) :=
    (hu.comp continuous_snd).smul (hd.comp (continuous_fst.sub (ha.comp continuous_snd)))
  obtain ⟨C, hC⟩ := ((isCompact_closedBall z 1).prod compact_sourceBand).exists_bound_of_continuousOn
    he.continuousOn
  have hi (w : ℝ × ℝ) : Continuous (fun p => u p • K (w - a p)) :=
    hu.smul (hK.continuous.comp (continuous_const.sub ha))
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun w p => u p • K (w - a p))
    (F' := fun w p => u p • fderiv ℝ K (w - a p))
    (closedBall_mem_nhds z zero_lt_one) (Eventually.of_forall fun w => (hi w).aestronglyMeasurable)
    ((hi z).continuousOn.integrableOn_compact compact_sourceBand)
    (hu.smul (hd.comp (continuous_const.sub ha))).aestronglyMeasurable ?_
    (integrableOn_const (C := C) compact_sourceBand.measure_lt_top.ne) ?_
  · filter_upwards [ae_restrict_mem compact_sourceBand.measurableSet] with p hp w hw
    exact hC (w,p) ⟨hw,hp⟩
  · refine ae_of_all _ fun p w _ => ?_
    have h : HasFDerivAt (fun w => K (w - a p)) (fderiv ℝ K (w - a p)) w := by
      simpa using! (hK.differentiable (by simp) (w - a p)).hasFDerivAt.comp w
        ((hasFDerivAt_id w).sub (hasFDerivAt_const (a p) w))
    exact h.const_smul (u p)

private theorem conv_smooth (hK : ContDiff ℝ ∞ K) (hu : Continuous u) (ha : Continuous a) :
    ContDiff ℝ ∞ (fun w => ∫ p in sourceBand, u p • K (w - a p)) := by
  apply contDiff_infty.mpr
  intro n
  induction n generalizing E with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    exact continuous_iff_continuousAt.mpr fun z => (conv_fderiv hK hu ha z).continuousAt
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    refine ⟨fun z => (conv_fderiv hK hu ha z).differentiableAt, by simp, ?_⟩
    rw [funext fun z => (conv_fderiv hK hu ha z).fderiv]
    exact ih (hK.fderiv_right (by simp))

theorem smooth_kernelConv {K u : ℝ → ℝ → ℝ} (hK : ContDiff ℝ ∞ K.uncurry)
    (hu : Continuous u.uncurry) (T : ℝ) : ContDiff ℝ ∞ (kernelConv K u T).uncurry := by
  have ha : Continuous (fun p : ℝ × ℝ => (T + p.1, p.2)) := by fun_prop
  simpa only [smul_eq_mul, mul_comm, Function.comp_def, Function.uncurry_def, Prod.fst_sub,
    Prod.snd_sub, kernelConv] using conv_smooth hK (hu.comp ha) ha

namespace RealBump

variable {F f c : ℝ → ℝ} {K : ℝ → ℝ → ℝ} (h : RealBump F f c)
include h

theorem smooth_adjustedPotential (hK : BandKernel K) (N : ℕ) (T : ℝ) :
    ContDiff ℝ ∞ (adjustedPotential F f K N T).uncurry :=
  (h.smooth_heatPotential N T).sub
    (smooth_kernelConv hK.smooth (h.smooth_truncNoise N T).continuous T)

theorem smooth_adjustedLimit (hK : BandKernel K) (hc : ∀ τ < 0, K τ = 0) (T : ℝ) :
    ContDiffOn ℝ ∞ (Negative.adjustedLimit F f c K T).Q.uncurry {p | p.1 < T} := by
  intro p hp
  obtain ⟨t, hpt, ht⟩ := exists_between (show p.1 < T from hp)
  obtain ⟨N, hN⟩ := (h.adjusted_limit_past hK hc ht).exists
  apply ContDiffAt.contDiffWithinAt
  apply (h.smooth_adjustedPotential hK N T).contDiffAt.congr_of_eventuallyEq
  filter_upwards [continuousAt_fst.eventually (gt_mem_nhds hpt)] with q hq
  exact (congrFun (hN q.1 (le_of_lt hq)) q.2).symm

end RealBump
end GPAM
