module

public import GPAM.UniquenessMaximum
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # The local Lipschitz bound for the reaction -/

public section

open Real Set
open scoped ContDiff Topology

namespace GPAM

variable {u v : ℝ → ℝ → ℂ} {g : ℂ → ℂ} {S : ℝ}

namespace PeriodicClassical

private theorem reaction_bound {A : Set (ℝ × ℝ)} (hA : IsCompact A)
    (hu : ContinuousOn u.uncurry A) (hv : ContinuousOn v.uncurry A)
    {ξ : ℝ → ℝ → ℝ} (hξ : ContinuousOn ξ.uncurry A) (hg : ContDiff ℝ 1 g) :
    ∃ L : ℝ, ∀ z ∈ A, ‖ξ z.1 z.2 • g (u z.1 z.2) - ξ z.1 z.2 • g (v z.1 z.2)‖ ≤
      L * ‖u z.1 z.2 - v z.1 z.2‖ := by
  obtain ⟨B, hb⟩ := hA.exists_bound_of_continuousOn hξ
  have hK := (hA.image_of_continuousOn hu).union (hA.image_of_continuousOn hv)
  obtain ⟨L, hl⟩ := hg.locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hK
  refine ⟨B * L, ?_⟩
  intro z hz
  have h := hl.dist_le_mul (u.uncurry z) (Or.inl (mem_image_of_mem _ hz))
    (v.uncurry z) (Or.inr (mem_image_of_mem _ hz))
  rw [dist_eq_norm, dist_eq_norm] at h
  rw [← smul_sub, norm_smul, mul_assoc]
  exact mul_le_mul (hb z hz) h (norm_nonneg _) ((norm_nonneg _).trans (hb z hz))

end PeriodicClassical
end GPAM
