module

public import GPAM.PeriodicKernel
public import GPAM.CausalConvolution
import all GPAM.CausalConvolution

/-!
# The singular integration identity on the cylinder

We compute the periodic convolution on the continuous spatial primitive W,
then take two spatial derivatives in the distributional sense. Both inner
and outer integrals use ordinary Lebesgue measure. The result holds on the
entire cover, with no omission at the explosion time.
-/

@[expose] public section
noncomputable section

open Set Real Filter Topology MeasureTheory
namespace GPAM.Six
open Negative Moment

/-- Space first, then time over the full source band. -/
def cylinderConv (G W : Field) (T t x : ℝ) :=
  ∫ s in Icc (-(log 2)⁻¹) 0, ∫ y in Icc (0:ℝ) (2*π),
    G (t-(T+s)) (x-y) * W (T+s) y

variable {F f c : ℝ → ℝ} {K W : Field} {T : ℝ} {B : ℝ}

private theorem space_formula (hc : Continuous W.uncurry)
    (hp : ∀ s, Function.Periodic (W s) (2*π)) (t x s : ℝ) :
    (∫ y in Icc (0:ℝ) (2*π), periodize Moment.heat.uncurry (t-s) (x-y) * W s y) =
      (Ioi (0:ℝ)).indicator (fun r => ∫ z : ℝ, W (t-r) (x+2*√r*z) * density z) (t-s) := by
  by_cases ht : 0 < t-s
  · rw [indicator_of_mem (show t-s ∈ Ioi 0 from ht),sub_sub_cancel,integral_Icc_eq_integral_Ioc]
    have hu : Continuous (fun y => (W s y : ℂ)) :=
      Complex.continuous_ofReal.comp (hc.comp (continuous_const.prodMk continuous_id))
    apply Complex.ofReal_injective
    rw [← integral_complex_ofReal,← integral_complex_ofReal]
    simpa only [heatAverage,Complex.ofReal_mul,Complex.real_smul,mul_comm (density _ : ℂ)] using
      periodic_heat_convolution ht hu ((hp s).comp Complex.ofReal) x
  rw [indicator_of_notMem (show t-s ∉ Ioi 0 from ht),periodic_heat_zero (not_lt.mp ht)]
  simp

private theorem cylinder_gaussian (hc : Continuous W.uncurry)
    (hp : ∀ s, Function.Periodic (W s) (2*π))
    (hz : ∀ s, s-T ∉ Icc (-(log 2)⁻¹) 0 → ∀ y, W s y = 0) :
    cylinderConv (periodize Moment.heat.uncurry) W T = gaussianPotential W := by
  funext t x
  let g (s : ℝ) := ∫ y in Icc (0:ℝ) (2*π), periodize Moment.heat.uncurry (t-s) (x-y) * W s y
  have he : cylinderConv (periodize Moment.heat.uncurry) W T t x = ∫ s, g s := by
    rw [← integral_add_left_eq_self g T]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs => ?_
    have ht : T+s-T ∉ Icc (-(log 2)⁻¹) 0 := by simpa using hs
    simp [hz (T+s) ht]
  rw [he,← integral_sub_left_eq_self g volume t,gaussianPotential,← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  dsimp only [g]
  rw [space_formula hc hp,sub_sub_cancel]

private theorem time_integrable (hc : Continuous W.uncurry) (hb : ∀ t x, |W t x| ≤ B)
    (hp : ∀ s, Function.Periodic (W s) (2*π)) (T t x : ℝ) :
    IntegrableOn (fun s => ∫ y in Icc (0:ℝ) (2*π),
      periodize Moment.heat.uncurry (t-(T+s)) (x-y) * W (T+s) y) (Icc (-(log 2)⁻¹) 0) := by
  let g (s z : ℝ) := W (t-s) (x+2*√s*z) * density z
  have hg : Continuous g.uncurry := (hc.comp (show Continuous
    (fun p : Point => (t-p.1,x+2*√p.1*p.2)) by fun_prop)).mul (density_continuous.comp continuous_snd)
  have he : Continuous (fun s => ∫ z, g s z) := by
    refine continuous_of_dominated (fun s => (hg.comp
      (continuous_const.prodMk continuous_id)).aestronglyMeasurable) ?_
      (density_integrable.abs.const_mul B) (ae_of_all _ fun z => hg.comp
        (continuous_id.prodMk continuous_const))
    intro s
    exact ae_of_all _ fun z => by
      unfold g
      rw [Real.norm_eq_abs,abs_mul]
      exact mul_le_mul_of_nonneg_right (hb _ _) (abs_nonneg _)
  have hcg : Continuous (fun s => ∫ z, g (t-(T+s)) z) := he.comp (by fun_prop)
  have hm : MeasurableSet {s : ℝ | 0 < t-(T+s)} := measurableSet_lt measurable_const (by fun_prop)
  simp_rw [space_formula hc hp]
  exact (hcg.integrableOn_Icc).indicator hm

private theorem shifted_heat_integrable (t x : ℝ) :
    IntegrableOn (fun y => periodize Moment.heat.uncurry t (x-y)) (Icc 0 (2*π)) := by
  rw [integrableOn_Icc_iff_integrableOn_Ioc]
  rcases le_or_gt t 0 with ht|ht
  · simp [periodic_heat_zero ht, IntegrableOn]
  have hi := integral_periodize ((heat_integrable t).comp_sub_left x)
  rw [integral_sub_left_eq_self,heat_mass ht] at hi
  by_contra hn
  apply (one_ne_zero : (1:ℝ) ≠ 0)
  refine hi.symm.trans (Eq.trans ?_ (integral_undef hn))
  apply setIntegral_congr_fun measurableSet_Ioc
  intro y _
  dsimp only [periodize]
  rw [← (Equiv.neg ℤ).tsum_eq]
  apply tsum_congr
  intro n
  simp only [Equiv.neg_apply,Int.cast_neg,Function.uncurry_apply_pair]
  congr 1
  ring

private theorem cylinder_difference (hc : Continuous W.uncurry) (hb : ∀ t x, |W t x| ≤ B)
    (hp : ∀ s, Function.Periodic (W s) (2*π)) (hk : Remainder K) (T : ℝ) :
    cylinderConv (periodize Moment.heat.uncurry - K) W T =
      cylinderConv (periodize Moment.heat.uncurry) W T - kernelConv K W T := by
  funext t x
  let r (s y : ℝ) := K (t-(T+s)) (x-y) * W (T+s) y
  have hr : Continuous r.uncurry :=
    (hk.smooth.continuous.comp (show Continuous (fun p : Point => (t-(T+p.1),x-p.2))
      by fun_prop)).mul (hc.comp (show Continuous (fun p : Point => (T+p.1,p.2)) by fun_prop))
  have hi : Continuous (fun s => ∫ y in Icc (0:ℝ) (2*π), r s y) := by
    simp_rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le two_pi_pos.le]
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hr _ _
  rw [Pi.sub_apply,Pi.sub_apply,kernelConv_eq_iterated hk.smooth.continuous hc]
  unfold cylinderConv
  rw [← integral_sub (time_integrable hc hb hp T t x) hi.integrableOn_Icc]
  refine setIntegral_congr_fun measurableSet_Icc fun s _ => ?_
  have hi' : IntegrableOn (fun y => periodize Moment.heat.uncurry (t-(T+s)) (x-y) * W (T+s) y)
      (Icc 0 (2*π)) :=
    (shifted_heat_integrable _ _).mul_bdd (hc.comp
      (continuous_const.prodMk continuous_id)).aestronglyMeasurable.restrict
        (ae_of_all _ fun y => hb (T+s) y)
  have hc' : Continuous (r s) := hr.comp (continuous_const.prodMk continuous_id)
  simp only [Pi.sub_apply,sub_mul]
  exact integral_sub hi' hc'.integrableOn_Icc

/-- The two derivatives may be applied to the primitive after ordinary
convolution with the singular kernel. The formula is an equality on
every compact test, including tests which meet the singular time. -/
def SingularIntegration (d : Data) (G : Field) (T : ℝ) : Prop :=
  ∃ W : Field, Continuous W.uncurry ∧ (∀ t, Function.Periodic (W t) (2*π)) ∧
    (∀ s, s-T ∉ Icc (-(log 2)⁻¹) 0 → ∀ y, W s y = 0) ∧
    Continuous (cylinderConv G W T).uncurry ∧
    ∀ φ : PlaneTest, d.noise φ = -inducedDistribution W (PlaneTest.dx (PlaneTest.dx φ)) ∧
      inducedDistribution d.Q φ =
        -inducedDistribution (cylinderConv G W T) (PlaneTest.dx (PlaneTest.dx φ))

theorem singular_integration (h : RealBump F f c) (hk : Remainder K) (T : ℝ) :
    SingularIntegration (adjustedLimit F f c K T) (periodize Moment.heat.uncurry - K) T := by
  let W := spatialPotential F T
  have hc : Continuous W.uncurry := h.continuous_spatialPotential T
  have hp (s : ℝ) : Function.Periodic (W s) (2*π) := by
    intro x
    exact tendsto_nhds_unique (h.tendsto_truncPotential T s (x+2*π))
      ((h.tendsto_truncPotential T s x).congr fun n => (truncPotential_periodic F n T s x).symm)
  obtain ⟨B,_,hb⟩ := h.holder_truncPotential (p := 5/4) (by norm_num) (by norm_num)
  have hB := (show ParabolicHolder W (2 - 5/4) B from
    ParabolicHolder.of_tendsto (h.tendsto_truncPotential T) (Eventually.of_forall (hb T))).bound
  have hz (s : ℝ) (hs : s-T ∉ Icc (-(log 2)⁻¹) 0) := h.spatialPotential_outside_band hs
  have hg := rough_continuous hc hB (D := T-(log 2)⁻¹)
    (fun s hs => hz s (fun h => by linarith [h.1]))
  have hK := smooth_kernelConv hk.smooth hc T
  refine ⟨W,hc,hp,hz,?_⟩
  rw [cylinder_difference hc hB hp hk,cylinder_gaussian hc hp hz]
  refine ⟨hg.sub hK.continuous,fun φ => ⟨h.noise_eq_neg_dxx T φ,?_⟩⟩
  let R := kernelConv (kernelDx (kernelDx K)) W T
  have hr : Continuous R.uncurry := continuous_kernelConv hk.dx.dx.smooth.continuous hc T
  have he : kernelDx (kernelDx (kernelConv K W T)) = R := hk.conv_mixed hc T [.space,.space]
  have hid := induced_dx_dx hK (show Continuous (-R).uncurry from hr.neg)
    (fun t x => congrArg Neg.neg (congrFun (congrFun he t) x)) φ
  rw [inducedDistribution_neg] at hid
  simp only [neg_apply,neg_inj] at hid
  obtain ⟨_,_,hq⟩ := h.heat_limit_holder (p := 5/4) (by norm_num) (by norm_num)
  have hv := continuous_potential (by norm_num : (0:ℝ) < 2-5/4) (hq T)
  rw [adjustedLimit_eq_global h hk,inducedDistribution_add hv hr,
    inducedDistribution_sub hg hK.continuous]
  simp only [add_apply,sub_apply,
    causal_convolution h T,hid,W]
  abel

theorem localized_integration (h : RealBump F f c) {χ : Moment.Plane → ℝ}
    (hχ : Cutoff χ) (T : ℝ) :
    SingularIntegration (adjustedLimit F f c (periodize (remainder χ)) T)
      (periodize (localKernel χ)) T := by
  simpa only [hχ.splitting,add_sub_cancel_right] using
    singular_integration h hχ.periodic_remainder T

end GPAM.Six
