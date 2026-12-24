module

public import GPAM.SmoothWindow
public import GPAM.WeakPotential
public import GPAM.KernelLimit

/-!
# Admissibility of the retained integration

Write ξ = −∂ₓ²W and let P be its full periodic heat potential, with zero
past. A smooth periodic remainder K acts on ξ by moving the two derivatives
to the kernel. Thus Q = P + (∂ₓ²K) ∗ W. Both weak equations here are on
the whole plane, including the explosion time. No distributional limit
is identified solely by testing in the smooth past.
-/

@[expose] public section
noncomputable section

open Real Set Filter Topology
open scoped ContDiff
namespace GPAM

def PlaneTest.centeredSpace (φ : PlaneTest) (y : ℝ) : PlaneTest where
  toFun p := (p.2-y) * φ p
  contDiff' := (contDiff_snd.sub contDiff_const).mul φ.contDiff
  hasCompactSupport' := φ.hasCompactSupport.mul_left (f := fun p : ℝ × ℝ => p.2-y)
  tsupport_subset' := subset_univ _

namespace Six
open Negative

variable {F f c : ℝ → ℝ} {K : Field}

/-- The product with X is ordinary distributional multiplication. -/
theorem coordinate_identity (h : RealBump F f c) (K : Field) (T : ℝ)
    (z : Point) (φ : PlaneTest) :
    realise (adjustedLimit F f c K T) z (unit .space) φ =
      noiseDistribution f T (φ.centeredSpace z.2) := by
  have he (ψ : PlaneTest) : Continuous (fun d : PlaneDistribution => d ψ) := continuous_eval_const _
  have hx := ((he φ).tendsto _).comp (h.tendsto_coordinate T z.1 z.2)
  have hn := ((he (φ.centeredSpace z.2)).tendsto _).comp (h.tendsto_distributions T).1
  simp only [realise, unit, adjustedLimit, zero_smul, one_smul, zero_add, add_zero]
  apply tendsto_nhds_unique hx
  refine hn.congr fun n => ?_
  have hξ := (h.smooth_truncNoise n T).continuous
  dsimp only [Function.comp_apply]
  rw [inducedDistribution_apply hξ, inducedDistribution_apply (coordinate_continuous hξ _ _)]
  congr 1
  funext t
  congr 1
  funext x
  change _ * ((x-z.2) * _) = ((x-z.2) * _) * _
  ring

/-- All polynomial and integration identities at the small cutoff.
The model bounds and convergence are stated in Six.ModelConvergence.
The primitive W is only used to evaluate the smooth remainder on ξ. -/
structure Admissible (d : Data) (K : Field) (T : ℝ) : Prop where
  identities : ModelIdentities d
  driver : ∀ z, realise d z (unit .driver) = d.noise
  spatial : ∀ z φ, realise d z (unit .space) φ = d.noise (PlaneTest.centeredSpace φ z.2)
  heat : ∃ P W : Field, Continuous P.uncurry ∧ Continuous W.uncurry ∧
    (∀ t, Function.Periodic (P t) (2*π) ∧ Function.Periodic (W t) (2*π)) ∧
    (∃ b, ∀ t < b, ∀ x, P t x = 0) ∧
    (∀ t, t-T ∉ Icc (-(log 2)⁻¹) 0 → ∀ x, W t x = 0) ∧
    (∀ φ : PlaneTest, weakHeat P φ = d.noise φ) ∧
    (∀ φ : PlaneTest, d.noise φ = -inducedDistribution W (PlaneTest.dx (PlaneTest.dx φ))) ∧
    d.Q = P + kernelConv (kernelDx (kernelDx K)) W T

end Six
end GPAM
