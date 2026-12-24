module

public import GPAM.SingularKernel
public import GPAM.NestedIntegration
import all GPAM.SingularKernel
import all GPAM.WaveKernel

/-!
# Localised integration on the spatial cover

Keeping the lag on the plane makes the spatial polynomial unambiguous.
For periodic input, unfolding the sum over spatial periods recovers the
same heat potential as in the six-symbol model.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Real Set Topology
namespace GPAM.Six.Integration
open Negative Moment Osc

variable {χ G : Plane → ℝ} {u K : Field}

def planeConv (G : Plane → ℝ) (u : Field) (t x : ℝ) :=
  ∫ p : Plane, G p * u (t-p.1) (x-p.2)

theorem local_integrable (h : Cutoff χ) : Integrable (localKernel χ) := by
  have he : weighted χ 0 0 = localKernel χ := by funext p; simp [weighted]
  rw [← he]
  exact h.integrable 0 0

theorem plane_integrable (hG : Integrable G) (hu : BandKernel u) (t x : ℝ) :
    Integrable (fun p : Plane => G p * u (t-p.1) (x-p.2)) := by
  obtain ⟨B,_,hb⟩ := hu.bounded
  exact hG.mul_bdd (hu.smooth.continuous.comp
    (show Continuous (fun p : Plane => (t-p.1,x-p.2)) by fun_prop)).aestronglyMeasurable
    (ae_of_all _ fun p => hb _ _)

theorem plane_dx (hG : Integrable G) (hu : BandKernel u) (t : ℝ) :
    Differentiable ℝ (planeConv G u t) := by
  obtain ⟨B,_,hb⟩ := hu.dx.bounded
  intro x
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun w (p : Plane) => G p * u (t-p.1) (w-p.2))
    (F' := fun w (p : Plane) => G p * kernelDx u (t-p.1) (w-p.2))
    (s := univ) (x₀ := x) univ_mem (.of_forall fun w =>
      (plane_integrable hG hu t w).aestronglyMeasurable)
    (plane_integrable hG hu t x)
    (plane_integrable hG hu.dx t x).aestronglyMeasurable
    (ae_of_all _ fun p w _ => ?_) (hG.abs.mul_const B)
    (ae_of_all _ fun p w _ => ?_)).2.differentiableAt
  · rw [norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_left (hb _ _) (abs_nonneg _)
  · simpa only [Function.comp_def,mul_one] using!
      ((((hu.space (t-p.1)).differentiable (by simp) (w-p.2)).hasDerivAt.comp w
        ((hasDerivAt_id' w).sub_const p.2)).const_mul (G p))

private theorem period_integral (h : Cutoff χ) (hu : BandKernel u) (s t x : ℝ) :
    (∫ y, localKernel χ (s,y) * u t (x-y)) =
      ∫ y in Icc (0:ℝ) (2*π), periodize (localKernel χ) s (x-y) * u t y := by
  obtain ⟨B,_,hb⟩ := hu.bounded
  have hc : Continuous (fun y => χ (s,y)) :=
    h.smooth.continuous.comp (continuous_const.prodMk continuous_id)
  have hc' : HasCompactSupport (fun y => χ (s,y)) :=
    HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := -(1:ℝ)/4) (b := 1/4)) (fun y hy => (h.support (a := (s,y)) hy).2)
  obtain ⟨D,hd⟩ := hc'.exists_bound_of_continuous hc
  have hi : Integrable (fun y => localKernel χ (s,y)) :=
    (heat_integrable s).bdd_mul hc.aestronglyMeasurable (ae_of_all _ hd)
  let f (y : ℝ) := localKernel χ (s,x-y) * u t y
  have hf : Integrable f :=
    (hi.comp_sub_left x).mul_bdd (hu.space t).continuous.aestronglyMeasurable
      (ae_of_all _ (hb t))
  rw [integral_Icc_eq_integral_Ioc,← integral_sub_left_eq_self _ volume x]
  simp only [sub_sub_cancel]
  refine Eq.trans (integral_periodize hf).symm ?_
  apply setIntegral_congr_fun measurableSet_Ioc
  intro y _
  dsimp only
  rw [← (Equiv.neg ℤ).tsum_eq]
  have hs (n : ℤ) : x - (y + ((-n:ℤ):ℝ) * (2*π)) = x - y + (n:ℝ) * (2*π) := by
    rw [Int.cast_neg]
    ring
  simp only [periodize,Equiv.neg_apply,f,(hu.periodic t).int_mul _ _,hs,tsum_mul_right]

private theorem conv_period (hK : Remainder K) (hu : BandKernel u) (t x : ℝ) :
    let r := fun s => ∫ y in Icc (0:ℝ) (2*π), K s (x-y) * u (t-s) y
    Integrable r ∧ conv K u t x = ∫ s, r s := by
  obtain ⟨B,hb⟩ := hu.band
  let r (s y : ℝ) := K (t-s) (x-y) * u s y
  have hr : Continuous r.uncurry :=
    (hK.smooth.continuous.comp (show Continuous (fun p : Plane => (t-p.1,x-p.2))
      by fun_prop)).mul hu.smooth.continuous
  let g (s : ℝ) := ∫ y in Icc (0:ℝ) (2*π), r s y
  have hi : Continuous g := by
    unfold g
    simp_rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le two_pi_pos.le]
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hr _ _
  have hs : HasCompactSupport g := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -B) (b := B)) ?_
    intro s h
    exact abs_le.mp (le_of_not_gt fun he => h (by simp [g,r,hb s he]))
  have he : conv K u t x = ∫ s, g s := by
    obtain ⟨L,hL,_,hl⟩ := hK.cut (t+B)
    rw [← conv_sameBelow hb hl t le_rfl,conv_iterated hL hu]
    refine integral_congr_ae (ae_of_all _ fun s => ?_)
    rcases le_or_gt |s| B with h|h
    · simp only [g,r,hl (t-s) (by linarith [neg_le_abs s])]
    simp [g,r,hb s h]
  rw [← integral_sub_left_eq_self g volume t] at he
  have hg := (show Integrable g from hi.integrable_of_hasCompactSupport hs).comp_sub_left t
  simpa only [g,r,sub_sub_cancel] using And.intro hg he

/-- Equality of the plane integral and the fixed periodic potential. -/
theorem plane_eq (h : Cutoff χ) (hu : BandKernel u) :
    planeConv (localKernel χ) u = smoothPotential (periodize (remainder χ)) u := by
  funext t x
  have hi := plane_integrable (local_integrable h) hu t x
  rw [Measure.volume_eq_prod] at hi
  obtain ⟨hr,he⟩ := conv_period h.periodic_remainder hu t x
  rw [planeConv,Measure.volume_eq_prod,integral_prod _ hi,smoothPotential,Pi.sub_apply,Pi.sub_apply,he,
    eq_sub_iff_add_eq,← integral_add hi.integral_prod_left hr,gaussianPotential,
    ← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  dsimp only
  rw [period_integral h hu]
  have hg := space_formula hu.smooth.continuous hu.periodic t x (t-s)
  simp only [sub_sub_cancel] at hg
  rw [← hg]
  have hk := h.periodic_remainder
  have hc : Continuous (fun y => periodize (remainder χ) s (x-y) * u (t-s) y) :=
    (hk.smooth.continuous.comp (show Continuous (fun y => (s,x-y)) by fun_prop)).mul
      (hu.space _).continuous
  obtain ⟨B,_,hb⟩ := hu.bounded
  have hp := (shifted_heat_integrable s x).mul_bdd (hu.space (t-s)).continuous.aestronglyMeasurable.restrict
    (ae_of_all _ (hb (t-s)))
  have heq : periodize (localKernel χ) = periodize Moment.heat.uncurry - periodize (remainder χ) :=
    by rw [h.splitting,add_sub_cancel_right]
  simp only [heq,Pi.sub_apply,sub_mul,integral_sub hp hc.integrableOn_Icc,sub_add_cancel]

end GPAM.Six.Integration
