module

public import GPAM.KernelLimit
public import GPAM.Threshold
import GPAM.Testing
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Negative parabolic regularity on order-two tests

Use the distribution −∂ₓ²W to act on all compactly supported C² tests,
and identify its restriction to smooth tests with the original driver.
The scale estimate is proved by testing on the spatial cover, without
invoking a characterisation by Littlewood–Paley projections.
-/

@[expose] public section
noncomputable section

open Set Real Filter Topology MeasureTheory TopologicalSpace
open scoped Distributions ContDiff
namespace GPAM
open Negative

abbrev PlaneTestTwo := 𝓓^{2}((⊤ : Opens Point), ℝ)
abbrev PlaneDistributionTwo := 𝓓'^{2}((⊤ : Opens Point), ℝ)

namespace PlaneTestTwo

/-- Inclusion of smooth compact tests in the order-two test space. -/
def ofSmooth : PlaneTest →L[ℝ] PlaneTestTwo := TestFunction.monoCLM ℝ

theorem ofSmooth_apply (φ : PlaneTest) : ⇑(ofSmooth φ) = ⇑φ := by
  rw [ofSmooth, TestFunction.monoCLM_apply, ite_eq_left (by simp)]

/-- Scaling by λ in space and λ² in time, normalised by λ⁻³. -/
def rescaled (φ : PlaneTestTwo) (hφ : UnitTest (fun t x => φ (t,x)))
    {δ : ℝ} (hδ : 0 < δ) (s y : ℝ) : PlaneTestTwo where
  toFun := (scaledTest (fun t x => φ (t,x)) δ s y).uncurry
  contDiff' := by
    have hc : ContDiff ℝ 2 φ := φ.contDiff
    change ContDiff ℝ 2 _
    unfold Function.uncurry scaledTest testSlice
    fun_prop
  hasCompactSupport' := by
    apply HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc.prod isCompact_Icc (s := Icc (s - δ ^ 2) (s + δ ^ 2))
        (t := Icc (y - δ) (y + δ)))
    intro p hp
    exact ⟨by_contra fun ht => hp (hφ.scaledTest_time_zero hδ ht),
      by_contra fun hx => hp (hφ.scaledTest_space_zero hδ hx)⟩
  tsupport_subset' := subset_univ _

private theorem dx_slice {n k : ℕ∞} (h : k+1 ≤ n) (φ : 𝓓^{n}((⊤ : Opens Point), ℝ))
    (t x : ℝ) :
    (TestFunction.lineDerivCLM ℝ (0,1) φ : 𝓓^{k}((⊤ : Opens Point), ℝ)) (t,x) =
      deriv (fun y => φ (t,y)) x := by
  rw [TestFunction.lineDerivCLM_eq_fderivCLM, TestFunction.fderivCLM_apply_of_le _ h]
  have hi : (1 : ℕ∞) ≤ n := le_trans (le_add_self) h
  have hd : HasDerivAt (fun y => (t,y)) (0,1) x :=
    (hasDerivAt_const _ t).prodMk (hasDerivAt_id' x)
  exact ((φ.contDiff.differentiable (by exact_mod_cast (zero_lt_one.trans_le hi).ne') (t,x)).hasFDerivAt.comp_hasDerivAt
    x hd).deriv.symm

def dxx (φ : PlaneTestTwo) : 𝓓^{0}((⊤ : Opens Point), ℝ) :=
  TestFunction.lineDerivCLM ℝ (0,1) (TestFunction.lineDerivCLM ℝ (k := 1) (0,1) φ)

theorem dxx_apply (φ : PlaneTestTwo) (t x : ℝ) :
    dxx φ (t,x) = deriv (deriv (fun y => φ (t,y))) x := by
  rw [dxx,dx_slice (by norm_num)]
  simp_rw [dx_slice (n := 2) (k := 1) (by norm_num)]

/-- A compact C² test on the parabolic unit ball needs just three
of the usual unit derivative estimates. The time derivatives and
mixed derivatives do not enter the norm estimate. -/
theorem unitTest_of_ball (φ : PlaneTestTwo)
    (hs : ∀ z ∈ tsupport φ, √|z.1| + |z.2| ≤ 1)
    (hb : ∀ z, |φ z| ≤ 1 ∧ |fderiv ℝ φ z (0,1)| ≤ 1 ∧ |φ.dxx z| ≤ 1) :
    UnitTest (fun t x => φ (t,x)) := by
  refine ⟨φ.continuous,fun t => ?_,?_⟩
  · have hc : ContDiff ℝ 2 φ := φ.contDiff
    refine ⟨hc.comp (contDiff_const.prodMk contDiff_id), ?_, fun x => (hb (t,x)).1, ?_, ?_⟩
    · apply closure_minimal _ isClosed_Icc
      intro x hx
      exact abs_le.mp ((le_add_of_nonneg_left (sqrt_nonneg _)).trans
        (hs (t,x) (subset_tsupport _ hx)))
    · intro x
      rw [← dx_slice (n := 2) (k := 1) (by norm_num) φ t x,
        TestFunction.lineDerivCLM_eq_fderivCLM, TestFunction.fderivCLM_apply_of_le _ (by norm_num)]
      exact (hb (t,x)).2.1
    intro x
    rw [← dxx_apply φ t x]
    exact (hb (t,x)).2.2
  intro t ht
  funext x
  apply image_eq_zero_of_notMem_tsupport
  intro htx
  have ha : √|t| ≤ 1 :=
    (le_add_of_nonneg_right (abs_nonneg x)).trans (hs (t,x) htx)
  exact ht (abs_le.mp (by simpa using (Real.sqrt_le_iff.mp ha).2))

end PlaneTestTwo

/-- A distribution of order at most two, defined by the continuous
spatial primitive W. -/
def orderTwo (W : Field) : PlaneDistributionTwo :=
  -(Distribution.lineDerivCLM (0,1) (Distribution.lineDerivCLM (n := 1) (0,1)
    (Distribution.ofFun ⊤ W.uncurry volume 0)))

/-- Slice formula for tests with two spatial derivatives. -/
def spatialAction (W φ : Field) : ℝ :=
  -(∫ t, ∫ x, W t x * deriv (deriv (φ t)) x)

theorem orderTwo_apply {W : Field} (hW : Continuous W.uncurry) (φ : PlaneTestTwo) :
    orderTwo W φ = spatialAction W (fun t x => φ (t,x)) := by
  have hi : Integrable (fun p : Point => φ.dxx p • W.uncurry p) (volume.prod volume) :=
    (φ.dxx.continuous.smul hW).integrable_of_hasCompactSupport φ.dxx.hasCompactSupport.smul_right
  change - - -(Distribution.ofFun ⊤ W.uncurry volume 0 φ.dxx) = _
  rw [neg_neg,Distribution.ofFun_apply (hW.locallyIntegrable.locallyIntegrableOn _),
    Measure.volume_eq_prod,integral_prod _ hi]
  simp only [spatialAction,smul_eq_mul,Function.uncurry_apply_pair,mul_comm,
    PlaneTestTwo.dxx_apply]

namespace RealBump

variable {F f c : ℝ → ℝ} (h : RealBump F f c)
include h

theorem orderTwo_agrees (T : ℝ) (φ : PlaneTest) :
    orderTwo (spatialPotential F T) (PlaneTestTwo.ofSmooth φ) = noiseDistribution f T φ := by
  rw [orderTwo_apply (h.continuous_spatialPotential T), h.noise_eq_neg_dxx,
    inducedDistribution_apply (h.continuous_spatialPotential T),spatialAction]
  simp only [PlaneTestTwo.ofSmooth_apply,PlaneTest.dx,
    PlaneTestTwo.dx_slice (n := ⊤) (k := ⊤) (by simp)]

/-- On spatial C² slices two integrations by parts give the same
extension even when the time variable is only continuous. -/
theorem spatialAction_rescaled {φ : Field} (hφ : UnitTest φ)
    {δ : ℝ} (hδ : 0 < δ) (T s y : ℝ) :
    spatialAction (spatialPotential F T) (scaledTest φ δ s y) =
      pairingLimit (fun n => truncNoise f n T) φ δ s y := by
  let ψ := scaledTest φ δ s y
  let g (n : ℕ) (t : ℝ) := ∫ x, truncNoise f n T t x * ψ t x
  let D (t x : ℝ) := deriv (deriv (ψ t)) x
  let w (t : ℝ) := -(∫ x, spatialPotential F T t x * D t x)
  obtain ⟨B,hB,hb⟩ := h.holder_truncPotential (p := 5/4) (by norm_num) (by norm_num)
  have hc (t : ℝ) : Continuous (D t) := by
    have hi : ContDiff ℝ 2 (ψ t) := (hφ.slice _).smooth_testSlice _ _
    exact (show ContDiff ℝ 1 (deriv (ψ t)) from hi.deriv').continuous_deriv_one
  have hi (t : ℝ) : Integrable (D t) :=
    (hc t).integrable_of_hasCompactSupport
      ((hφ.slice _).compact_testSlice hδ y).deriv.deriv
  have he (n : ℕ) (t : ℝ) : g n t = -(∫ x, truncPotential F n T t x * D t x) := by
    have hF : ContDiff ℝ ∞ (truncPotential F n T t) :=
      (h.smooth_truncPotential n T).comp (contDiff_const.prodMk contDiff_id)
    have hψ : ContDiff ℝ 2 (ψ t) := (hφ.slice _).smooth_testSlice _ _
    simpa only [one_pow,one_mul] using integral_neg_deriv_deriv_dilate hF
      (h.truncNoise_eq n T t) hψ ((hφ.slice _).compact_testSlice hδ y) 1
  have hd (n : ℕ) (t x : ℝ) : ‖truncPotential F n T t x * D t x‖ ≤ B * ‖D t x‖ := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right ((hb T n).bound t x) (norm_nonneg _)
  have hlim (t : ℝ) : Tendsto (fun n => g n t) atTop (𝓝 (w t)) := by
    simp_rw [he]
    apply Tendsto.neg
    refine tendsto_integral_of_dominated_convergence (fun x => B * ‖D t x‖)
      (fun n => ?_) ((hi t).norm.const_mul _) (fun n => ae_of_all _ (hd n t))
      (ae_of_all _ fun x => (h.tendsto_truncPotential T t x).mul_const _)
    have h' : Continuous (truncPotential F n T t) :=
      (h.smooth_truncPotential n T).continuous.comp (continuous_const.prodMk continuous_id)
    exact (h'.mul (hc t)).aestronglyMeasurable
  let I := Icc (s-δ^2) (s+δ^2)
  let A := B * (2/δ^4)
  have hdom (n : ℕ) (t : ℝ) : ‖g n t‖ ≤ I.indicator (fun _ => A) t := by
    by_cases ht : t ∈ I
    · rw [indicator_of_mem ht, he, norm_neg]
      refine (norm_integral_le_of_norm_le ((hi t).norm.const_mul B) (.of_forall (hd n t))).trans ?_
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left ((hφ.slice _).integral_deriv_deriv_testSlice hδ y) hB.le
    simp only [indicator_of_notMem ht,g,ψ,hφ.scaledTest_time_zero hδ ht,mul_zero,
      integral_zero,norm_zero,le_refl]
  have hdom' : Integrable (I.indicator (fun _ => A)) :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const isCompact_Icc.measure_lt_top.ne)
  have hv : Tendsto (fun n => testPair (truncNoise f n T) φ δ s y) atTop (𝓝 (∫ t, w t)) :=
    tendsto_integral_of_dominated_convergence (F := g) _
      (fun n => (hφ.integrable_time (h.smooth_truncNoise n T).continuous hδ s y).aestronglyMeasurable)
      hdom' (fun n => ae_of_all _ (hdom n)) (ae_of_all _ hlim)
  simpa only [w,D,ψ,integral_neg,spatialAction] using
    tendsto_nhds_unique hv (h.tendsto_truncations T hφ hδ s y).1

theorem orderTwo_rescaled (T : ℝ) (φ : PlaneTestTwo)
    (hφ : UnitTest (fun t x => φ (t,x))) {δ : ℝ} (hδ : 0 < δ) (s y : ℝ) :
    orderTwo (spatialPotential F T) (φ.rescaled hφ hδ s y) =
      pairingLimit (fun n => truncNoise f n T) (fun t x => φ (t,x)) δ s y := by
  rw [orderTwo_apply (h.continuous_spatialPotential T)]
  exact h.spatialAction_rescaled hφ hδ T s y

end RealBump

/-- Uniform testing with order-two compact tests at every parabolic
scale at most one, on the full space-time cover. -/
def TestedTwo (D : PlaneDistributionTwo) (a B : ℝ) : Prop :=
  ∀ φ : PlaneTestTwo, ∀ hφ : UnitTest (fun t x => φ (t,x)),
    ∀ δ : ℝ, ∀ hδ : 0 < δ, δ ≤ 1 → ∀ s y : ℝ, |D (φ.rescaled hφ hδ s y)| ≤ B * δ ^ a

namespace RealBump

variable {F f c : ℝ → ℝ} (h : RealBump F f c)
include h

/-- Uniform bounds for the same distribution, with no restriction
on whether the test straddles the explosion time. -/
theorem orderTwo_bound {p : ℝ} (hp : 1 < p) (hp' : p < 4/3) :
    ∃ B : ℝ, 0 < B ∧ ∀ T, TestedTwo (orderTwo (spatialPotential F T)) (-p) B := by
  obtain ⟨B,hB,hb⟩ := h.truncation_bounds hp hp'
  refine ⟨B,hB,fun T φ hφ δ hδ _ s y => ?_⟩
  rw [h.orderTwo_rescaled T φ hφ hδ]
  exact le_of_tendsto (h.tendsto_truncations T hφ hδ s y).1.abs
    (Eventually.of_forall fun n => (hb T n).1 _ hφ δ hδ s y)

theorem noise_orderTwo (T : ℝ) :
    ∃ D : PlaneDistributionTwo,
      (∀ φ : PlaneTest, D (PlaneTestTwo.ofSmooth φ) = noiseDistribution f T φ) ∧
      ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, 0 < B ∧ TestedTwo D (-1-ε) B := by
  refine ⟨orderTwo (spatialPotential F T),h.orderTwo_agrees T,?_⟩
  intro ε hε
  let a := min (ε / 2) (1 / 6)
  have ha : 0 < a := by unfold a; positivity
  have ha₁ : a ≤ ε / 2 := min_le_left ..
  have ha₂ : a ≤ 1 / 6 := min_le_right ..
  obtain ⟨B,hB,hb⟩ := h.orderTwo_bound (p := 1+a) (by linarith) (by linarith)
  refine ⟨B,hB,fun φ hφ δ hδ hδ' s y => ?_⟩
  exact (hb T φ hφ δ hδ hδ' s y).trans
    (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_ge hδ hδ' (by linarith)) hB.le)

/-- No order-two extension agreeing on smooth tests can satisfy the
endpoint estimate. -/
theorem no_orderTwo_endpoint {T : ℝ} {D : PlaneDistributionTwo}
    (hd : ∀ φ : PlaneTest, D (PlaneTestTwo.ofSmooth φ) = noiseDistribution f T φ) (B : ℝ) :
    ¬ TestedTwo D (-1) B := by
  intro hb
  obtain ⟨φ,hφ,_,hf⟩ := h.noise_not_order_neg_one
  obtain ⟨δ,hδ,s,y,hd',_,_,_,_,hh⟩ := hf T 1 zero_lt_one B
  let ψ := PlaneTestTwo.ofSmooth φ
  have he : ⇑ψ = ⇑φ := PlaneTestTwo.ofSmooth_apply _
  have hψ : UnitTest (fun t x => ψ (t,x)) := by rw [he]; exact hφ
  have hr : ψ.rescaled hψ hδ s y = PlaneTestTwo.ofSmooth (φ.rescaled hφ hδ s y) := by
    apply TestFunction.ext
    intro z
    rw [PlaneTestTwo.ofSmooth_apply]
    change scaledTest (fun t x => ψ (t,x)) δ s y z.1 z.2 = _
    rw [he]
    rfl
  have hb' := hb ψ hψ δ hδ hd' s y
  rw [hr,hd,Real.rpow_neg_one] at hb'
  exact hh.not_ge hb'

end RealBump
end GPAM
