module

public import GPAM.SpatialLevel
public import GPAM.SpatialDriver
public import GPAM.TimeRegular
public import GPAM.EntireModel

/-! Proposition 3.2 and its parabolic consequences on the entire cylinder.
The uniform bounds are taken over every time, including the terminal slice. -/

@[expose] public section
noncomputable section

open Real
namespace GPAM.Six
open Negative

structure SpatialEstimates (F f c : ℝ → ℝ) (K : Field) (T β : ℝ) : Prop where
  driver : SpatialLinfty (noise f T) (-β)
  energy : SpatialLinfty (spatialPotential F T * noise f T - counterterm c T) (2-2*β)
  convergence : ∀ ε : ℝ, 0 < ε → ∃ J : ℕ, ∀ n ≥ J,
    SpatialBound (truncNoise f n T - noise f T) (-β) ε ∧
    SpatialBound (truncZ F f c n T - (spatialPotential F T * noise f T - counterterm c T))
      (2-2*β) ε ∧
    ParabolicHolder (adjustedPotential F f K n T - (adjustedLimit F f c K T).Q) (2-β) ε
  centered : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
    SpatialLevelBound (secondLevel f c n T (adjustedPotential F f K n T)) (2-2*β) C
  differences : ∀ ε : ℝ, 0 < ε → ∃ J : ℕ, ∀ m ≥ J, ∀ n ≥ J,
    SpatialLevelBound (secondLevel f c n T (adjustedPotential F f K n T) -
      secondLevel f c m T (adjustedPotential F f K m T)) (2-2*β) ε

theorem spatial_estimates {F f c : ℝ → ℝ} {K : Field} {β : ℝ}
    (h : RealBump F f c) (hK : Remainder K) (hk : BoundedPartials K)
    (T : ℝ) (hb : 1 < β) (hb' : β < 4/3) : SpatialEstimates F f c K T β := by
  obtain ⟨A,hA,hξ⟩ := h.spatial_bounds hb hb'
  obtain ⟨hc,hd⟩ := hK.spatial_level hk h T hb hb' ⟨A,hA,hξ T⟩ (fun ε he => by
    obtain ⟨J,hJ⟩ := h.spatial_cauchy hb hb' he
    exact ⟨J,hJ T⟩)
  obtain ⟨hs,he,_⟩ := TimeRegular.time_regularity h hK hk T hb hb'
  refine ⟨spatialLinfty_of_smooth le_rfl hs hA ?_,
    spatialLinfty_of_smooth le_rfl he hA ?_,?_,hc,hd⟩
  · intro t φ hφ δ hδ h₁ y
    obtain ⟨n,hx,_⟩ := (h.stable_slice T t).exists
    rw [← hx]
    exact (hξ T n).1 t φ hφ δ hδ h₁ y
  · intro t φ hφ δ hδ h₁ y
    obtain ⟨n,_,_,hz⟩ := (h.stable_slice T t).exists
    rw [← hz]
    exact (hξ T n).2 t φ hφ δ hδ h₁ y
  intro ε hε
  obtain ⟨J,hJ⟩ := h.spatial_convergence hb hb' hε
  obtain ⟨L,hL⟩ := hK.holder_limit hk h T hb hb' hε
  refine ⟨max J L, fun n hn => ?_⟩
  obtain ⟨hu,hv⟩ := hJ T n ((le_max_left ..).trans hn)
  exact ⟨hu,hv,hL n ((le_max_right ..).trans hn)⟩

end GPAM.Six
