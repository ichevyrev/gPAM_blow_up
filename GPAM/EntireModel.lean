module

public import GPAM.EntireTempered

/-! # Proposition 4.1 for the fixed, global integration kernel -/

@[expose] public section
noncomputable section

open Set Filter Topology Real
namespace GPAM.Six
open Negative

/-- All conclusions use the same untruncated smooth remainder K. The
distributional limits are in Mathlib's compact-convergence topology.
The variable-subtraction sequence here is distinct from the final
constant-renormalised canonical approximations. -/
structure EntireModel (F f c : ℝ → ℝ) (K : Field) (T β : ℝ) : Prop where
  estimates : GlobalBounds F f c K T β
  smooth : ∀ n, SmoothModel (adjustedTruncation F f c K T n) (truncNoise f n T)
    (truncCounterterm c n T) K T
  periodic_approximations : ∀ n, PeriodicModel (adjustedTruncation F f c K T n)
  tempered_approximations : ∀ n, TemperedModel (adjustedTruncation F f c K T n)
  convergence : ModelConvergence (adjustedTruncation F f c K T) (adjustedLimit F f c K T) β
  strips : StripConvergence (adjustedTruncation F f c K T) (adjustedLimit F f c K T) β
  driver : Tendsto (fun n => (adjustedTruncation F f c K T n).noise) atTop
    (𝓝 (adjustedLimit F f c K T).noise)
  uncentred_product : Tendsto (fun n => (adjustedTruncation F f c K T n).product) atTop
    (𝓝 (adjustedLimit F f c K T).product)
  support : ∀ φ : PlaneTest, let d := adjustedLimit F f c K T
    d.noise (φ.translateSpace (2*π)) = d.noise φ ∧
    d.product (φ.translateSpace (2*π)) = d.product φ ∧
    ((∀ p ∈ tsupport φ, p.1-T ∉ Icc (-(log 2)⁻¹) 0) →
      d.noise φ = 0 ∧ d.product φ = 0)
  admissible : Admissible (adjustedLimit F f c K T) K T
  periodic : PeriodicModel (adjustedLimit F f c K T)
  tempered : TemperedModel (adjustedLimit F f c K T)
  agreement : ∀ S < T, ∀ᶠ n in atTop,
    AgreeThrough (adjustedTruncation F f c K T n) (adjustedLimit F f c K T) S

theorem entire_model {F f c : ℝ → ℝ} {K : Field} {β : ℝ}
    (h : RealBump F f c) (hK : Remainder K) (hk : BoundedPartials K)
    (T : ℝ) (hb : 1 < β) (hb' : β < 4/3) : EntireModel F f c K T β :=
  ⟨global_bounds h hK hk T hb hb',smooth_model_global h hK T,
    fun n => (smooth_model_global h hK T n).periodic,tempered_truncation h hK hk T,
    model_convergence_global h hK hk T hb hb',truncation_strips h hK T hb hb',
    (h.tendsto_distributions T).1,truncation_tendsto_product h hK T,
    global_distributions h hK T,admissible_global h hK T,periodic_global h hK T,
    tempered_limit h hK hk T,fun _ hS => truncations_agree h hK hS⟩

end GPAM.Six
