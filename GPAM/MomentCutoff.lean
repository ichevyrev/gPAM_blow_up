module

public import GPAM.MomentPlane
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! # Localisation by a signed cutoff

The cutoff stays one on a neighbourhood of the pole. Multiplying by
the causal heat kernel yields a compact kernel smooth off the pole
and a smooth causal remainder. Absolute integrability is included in
the moment estimates.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Real Set Topology
open scoped ContDiff

namespace GPAM.Moment

abbrev Plane := ℝ × ℝ

def box : Set Plane := Icc (-1/16) (1/16) ×ˢ Icc (-1/4) (1/4)

theorem compact_box : IsCompact box := isCompact_Icc.prod isCompact_Icc

structure Cutoff (χ : Plane → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ χ
  near : χ =ᶠ[𝓝 0] 1
  support : Function.support χ ⊆ box

variable {χ : Plane → ℝ}

theorem cutoff_exists : ∃ χ : Plane → ℝ, Cutoff χ := by
  let a : ContDiffBump (0:ℝ) := ⟨1/32,1/16,by norm_num,by norm_num⟩
  let b : ContDiffBump (0:ℝ) := ⟨1/8,1/4,by norm_num,by norm_num⟩
  refine ⟨fun p => a p.1 * b p.2,
    (a.contDiff.comp contDiff_fst).mul (b.contDiff.comp contDiff_snd),?_,?_⟩
  · filter_upwards [continuousAt_fst.eventually a.eventuallyEq_one,
      continuousAt_snd.eventually b.eventuallyEq_one] with p ha hb
    simp [ha,hb]
  intro p hp
  have ha : |p.1| ≤ 1/16 := le_of_not_gt fun h => hp (by
    simp [a.zero_of_le_dist (show a.rOut ≤ dist p.1 0 by simpa [a] using h.le)])
  have hb : |p.2| ≤ 1/4 := le_of_not_gt fun h => hp (by
    simp [b.zero_of_le_dist (show b.rOut ≤ dist p.2 0 by simpa [b] using h.le)])
  exact ⟨by simpa only [neg_div,mem_Icc] using abs_le.mp ha,by simpa only [neg_div,mem_Icc] using abs_le.mp hb⟩

def localKernel (χ : Plane → ℝ) (p : Plane) := χ p * heat p.1 p.2

def remainder (χ : Plane → ℝ) (p : Plane) := heat p.1 p.2 - localKernel χ p

theorem Cutoff.compact (h : Cutoff χ) : HasCompactSupport (localKernel χ) :=
  HasCompactSupport.of_support_subset_isCompact compact_box
    (fun p hp => h.support (show χ p ≠ 0 from fun e => hp (by simp [localKernel,e])))

theorem Cutoff.smooth_outside (h : Cutoff χ) {p : Plane} (hp : p ≠ 0) :
    ContDiffAt ℝ ∞ (localKernel χ) p := h.smooth.contDiffAt.mul (heat_smooth hp)

theorem Cutoff.smooth_remainder (h : Cutoff χ) : ContDiff ℝ ∞ (remainder χ) := by
  refine contDiff_iff_contDiffAt.mpr fun p => ?_
  by_cases hp : p = 0
  · subst p
    refine (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [h.near] with q hq
    simp [remainder,localKernel,hq]
  exact (heat_smooth hp).sub (h.smooth_outside hp)

theorem causal (χ : Plane → ℝ) {t : ℝ} (ht : t ≤ 0) (x : ℝ) :
    localKernel χ (t,x) = 0 ∧ remainder χ (t,x) = 0 := by
  simp [localKernel,remainder,heat_zero ht]

private def shortHeat (p : Plane) :=
  if p.1 ≤ 1 then heat p.1 p.2 else 0

private theorem short_integrable : Integrable shortHeat := by
  have hm : Measurable shortHeat := by
    unfold shortHeat heat density
    refine Measurable.ite (isClosed_le continuous_fst continuous_const).measurableSet
      (Measurable.ite (isOpen_lt continuous_const continuous_fst).measurableSet ?_
        measurable_const) measurable_const
    fun_prop
  rw [Measure.volume_eq_prod,integrable_prod_iff hm.aestronglyMeasurable]
  constructor
  · refine ae_of_all _ fun t => ?_
    by_cases ht : t ≤ 1
    · simpa only [shortHeat,ite_eq_left ht] using heat_integrable t
    simp [shortHeat,ht]
  have he : (fun t => ∫ x, ‖shortHeat (t,x)‖) = (Ioc (0:ℝ) 1).indicator (fun _ => (1:ℝ)) := by
    funext t
    by_cases ht : t ≤ 1
    · by_cases h : 0 < t
      · rw [indicator_of_mem (show t ∈ Ioc (0:ℝ) 1 from ⟨h,ht⟩)]
        simpa only [shortHeat,ite_eq_left ht,norm_eq_abs,abs_of_pos (heat_pos h _)]
          using heat_mass h
      simp [shortHeat,ht,h,heat_zero (not_lt.mp h)]
    simp [shortHeat,ht]
  rw [he,integrable_indicator_iff measurableSet_Ioc]
  exact integrableOn_const (by rw [Real.volume_Ioc]; finiteness)

def weighted (χ : Plane → ℝ) (m n : ℕ) (p : Plane) :=
  p.1^m * p.2^n * localKernel χ p

def moment (χ : Plane → ℝ) (m n : ℕ) := ∫ p : Plane, weighted χ m n p

theorem Cutoff.integrable (h : Cutoff χ) (m n : ℕ) :
    Integrable (weighted χ m n) := by
  let g (p : Plane) := p.1^m * p.2^n * χ p
  have hc : Continuous g := ((continuous_fst.pow m).mul (continuous_snd.pow n)).mul h.smooth.continuous
  have hz (p : Plane) (hp : p ∉ box) : χ p = 0 := by
    exact Function.notMem_support.mp fun ha => hp (h.support ha)
  have hk : HasCompactSupport g := HasCompactSupport.of_support_subset_isCompact compact_box
    fun p hp => by by_contra ha; exact hp (by simp [g,hz p ha])
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuous hc
  have he : weighted χ m n = fun p => g p * shortHeat p := by
    funext p
    by_cases ht : p.1 ≤ 1
    · simp [weighted,g,localKernel,shortHeat,ht,mul_assoc]
    have hn : p ∉ box := fun h => ht (h.1.2.trans (by norm_num))
    simp [weighted,g,localKernel,hz p hn]
  rw [he]
  exact short_integrable.bdd_mul hc.aestronglyMeasurable (ae_of_all _ hB)

end GPAM.Moment
