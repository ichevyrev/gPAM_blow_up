module

public import GPAM.Distribution
public import GPAM.SmoothPotential
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # The causal potential solves the heat equation on the whole plane

Move the time derivative and both spatial derivatives onto the test before passing
to the limit. No restriction is imposed on the support relative to the explosion time. -/

@[expose] public section
noncomputable section

open MeasureTheory Filter
open scoped ContDiff Topology Distributions

namespace GPAM

def PlaneTest.dt : PlaneTest →L[ℝ] PlaneTest := TestFunction.lineDerivCLM ℝ (1, 0)

/-- The formal adjoint of the heat operator on compactly supported smooth tests. -/
def PlaneTest.adjointHeat (φ : PlaneTest) : PlaneTest :=
  -PlaneTest.dt φ - PlaneTest.dx (PlaneTest.dx φ)

/-- Pairing of the distributional heat operator applied to a field with a test. -/
def weakHeat (Q : ℝ → ℝ → ℝ) (φ : PlaneTest) : ℝ :=
  ∫ p : ℝ × ℝ, Q.uncurry p * φ.adjointHeat p

namespace WeakPotential

private def D (v : ℝ × ℝ) (U : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  fderiv ℝ U p v

variable {U : ℝ × ℝ → ℝ}

private theorem smooth_D (h : ContDiff ℝ ∞ U) (v : ℝ × ℝ) :
    ContDiff ℝ ∞ (D v U) :=
  (h.fderiv_right (by simp)).clm_apply contDiff_const

private theorem integrable_pair (h : ContDiff ℝ ∞ U) (φ : PlaneTest) :
    Integrable (fun p => U p * φ p) :=
  (h.continuous.mul φ.continuous).integrable_of_hasCompactSupport φ.hasCompactSupport.mul_left

private theorem integrate_by_parts (h : ContDiff ℝ ∞ U) (v : ℝ × ℝ) (φ : PlaneTest) :
    (∫ p, U p * (TestFunction.lineDerivCLM ℝ v φ : PlaneTest) p) =
      -(∫ p, D v U p * φ p) := by
  have he : ⇑(TestFunction.lineDerivCLM ℝ v φ : PlaneTest) =
      fun p => fderiv ℝ (⇑φ) p v := by
    funext p
    rw [TestFunction.lineDerivCLM_eq_fderivCLM, TestFunction.fderivCLM_apply_of_le _ (by simp)]
  have hi := integrable_pair h (TestFunction.lineDerivCLM ℝ v φ)
  rw [he] at hi ⊢
  have : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) := by
    rw [Measure.volume_eq_prod]
    infer_instance
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (v := v)
    (integrable_pair (smooth_D h v) φ) hi (integrable_pair h φ)
    (fun p _ => h.differentiable (by simp) p) (fun p _ => φ.contDiff.differentiable (by simp) p)

private theorem dx_eq (h : ContDiff ℝ ∞ U) (t : ℝ) :
    deriv (fun x => U (t,x)) = fun x => D (0,1) U (t,x) := by
  funext x
  have hd : HasDerivAt (fun y => (t,y)) (0,1) x :=
    (hasDerivAt_const _ t).prodMk (hasDerivAt_id' x)
  exact ((h.differentiable (by simp) (t,x)).hasFDerivAt.comp_hasDerivAt x hd).deriv

private theorem dxx_eq {Q : ℝ → ℝ → ℝ} (h : ContDiff ℝ ∞ Q.uncurry) (p : ℝ × ℝ) :
    deriv (deriv (Q p.1)) p.2 = D (0,1) (D (0,1) Q.uncurry) p := by
  have hx : deriv (Q p.1) = fun x => D (0,1) Q.uncurry (p.1,x) := dx_eq h p.1
  rw [hx, dx_eq (smooth_D h (0,1))]

private theorem heat_eq {Q : ℝ → ℝ → ℝ} (h : ContDiff ℝ ∞ Q.uncurry) (p : ℝ × ℝ) :
    scalarHeat Q p.1 p.2 = D (1,0) Q.uncurry p - D (0,1) (D (0,1) Q.uncurry) p := by
  have hd : HasDerivAt (fun s => (s,p.2)) (1,0) p.1 :=
    (hasDerivAt_id' p.1).prodMk (hasDerivAt_const _ p.2)
  have ht' := (h.differentiable (by simp) (p.1,p.2)).hasFDerivAt.comp_hasDerivAt p.1 hd
  have ht : deriv (fun s => Q s p.2) p.1 = D (1,0) Q.uncurry p := ht'.deriv
  rw [scalarHeat, ht, dxx_eq h p]

end WeakPotential

open WeakPotential

/-- Distributional identity for the spatial potential of a smooth noise. -/
theorem induced_dx_dx {Q ξ : ℝ → ℝ → ℝ} (hq : ContDiff ℝ ∞ Q.uncurry)
    (hξ : Continuous ξ.uncurry) (he : ∀ t x, -deriv (deriv (Q t)) x = ξ t x)
    (φ : PlaneTest) : inducedDistribution ξ φ =
      -inducedDistribution Q (PlaneTest.dx (PlaneTest.dx φ)) := by
  have hp (p : ℝ × ℝ) : φ p • ξ.uncurry p = -(D (0,1) (D (0,1) Q.uncurry) p * φ p) := by
    rw [Function.uncurry_apply_pair, ← he, dxx_eq hq p, smul_eq_mul, mul_comm, neg_mul]
  have hq' (ψ : PlaneTest) (p : ℝ × ℝ) : ψ p • Q.uncurry p = Q.uncurry p * ψ p :=
    mul_comm _ _
  rw [inducedDistribution, inducedDistribution,
    Distribution.ofFun_apply (hξ.locallyIntegrable.locallyIntegrableOn _),
    Distribution.ofFun_apply (hq.continuous.locallyIntegrable.locallyIntegrableOn _)]
  simp_rw [hp, hq']
  rw [integral_neg, PlaneTest.dx, integrate_by_parts hq, integrate_by_parts (smooth_D hq _),
    neg_neg]

theorem weakHeat_of_smooth {Q ξ : ℝ → ℝ → ℝ} (hq : ContDiff ℝ ∞ Q.uncurry)
    (hξ : Continuous ξ.uncurry) (he : ∀ t x, scalarHeat Q t x = ξ t x) (φ : PlaneTest) :
    weakHeat Q φ = inducedDistribution ξ φ := by
  have hp (p : ℝ × ℝ) : φ p • ξ.uncurry p =
      D (1,0) Q.uncurry p * φ p - D (0,1) (D (0,1) Q.uncurry) p * φ p := by
    rw [Function.uncurry_apply_pair, ← he, heat_eq hq, smul_eq_mul, mul_comm, sub_mul]
  have hadj (p : ℝ × ℝ) : Q.uncurry p * φ.adjointHeat p =
      -(Q.uncurry p * PlaneTest.dt φ p) - Q.uncurry p * PlaneTest.dx (PlaneTest.dx φ) p := by
    simp only [PlaneTest.adjointHeat, FunLike.coe_sub, FunLike.coe_neg, Pi.sub_apply,
      Pi.neg_apply, mul_sub, mul_neg]
  rw [weakHeat, inducedDistribution, Distribution.ofFun_apply (hξ.locallyIntegrable.locallyIntegrableOn _)]
  simp_rw [hp, hadj]
  rw [integral_sub (f := fun p => -(Q.uncurry p * PlaneTest.dt φ p))
      (integrable_pair hq (PlaneTest.dt φ)).neg
      (integrable_pair hq (PlaneTest.dx (PlaneTest.dx φ))), integral_neg,
    integral_sub (integrable_pair (smooth_D hq _) φ)
      (integrable_pair (smooth_D (smooth_D hq _) _) φ),
    PlaneTest.dt, PlaneTest.dx, integrate_by_parts hq, integrate_by_parts hq,
    integrate_by_parts (smooth_D hq _), neg_neg, neg_neg]

namespace RealBump

variable {F f c : ℝ → ℝ} (h : RealBump F f c)
include h

theorem weak_heat_truncation (n : ℕ) (T : ℝ) (φ : PlaneTest) :
    weakHeat (heatPotential F n T) φ = inducedDistribution (truncNoise f n T) φ :=
  weakHeat_of_smooth (h.smooth_heatPotential n T) (h.smooth_truncNoise n T).continuous
    (h.heatPotential_eq n T) φ

/-- The limiting heat potential solves the distributional equation even across time `T`. -/
theorem weak_heat_limit (T : ℝ) (φ : PlaneTest) :
    weakHeat (holderLimit (fun n => heatPotential F n T)) φ = noiseDistribution f T φ := by
  have hc : Continuous (fun V : PlaneDistribution => V φ) := continuous_eval_const _
  refine tendsto_nhds_unique (f := fun n => weakHeat (heatPotential F n T) φ) ?_
    (((hc.tendsto _).comp (h.tendsto_distributions T).1).congr
      fun n => (h.weak_heat_truncation n T φ).symm)
  obtain ⟨C, _, hb⟩ := h.heat_holder_bound (p := 5/4) (by norm_num) (by norm_num)
  exact tendsto_integral_of_dominated_convergence (fun p => C * ‖φ.adjointHeat p‖)
    (fun n => (integrable_pair (h.smooth_heatPotential n T) φ.adjointHeat).aestronglyMeasurable)
    ((φ.adjointHeat.continuous.integrable_of_hasCompactSupport φ.adjointHeat.hasCompactSupport).norm.const_mul C)
    (fun n => ae_of_all _ fun p => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right ((hb T n).bound p.1 p.2) (norm_nonneg _))
    (ae_of_all _ fun p => (h.tendsto_heatPotential T p.1 p.2).mul_const _)

end RealBump
end GPAM
