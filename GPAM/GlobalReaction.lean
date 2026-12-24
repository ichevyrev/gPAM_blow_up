module

public import GPAM.MildUnique
public import GPAM.Kernel
import Mathlib.Analysis.Calculus.MeanValue

/-! # Global bounds on the reaction in the smooth approximating equations -/

@[expose] public section
noncomputable section

open Real Set
open scoped NNReal ContDiff
namespace GPAM

/-- State dependence at a fixed space-time point. -/
def smoothReaction (ξ C : ℝ → ℝ → ℝ) (g : ℂ → ℂ) (t x : ℝ) (z : ℂ) :=
  ξ t x • g z - C t x • fderiv ℝ g z (g z)

/-- The bounds can depend on the driver and the renormalisation constant. -/
structure ReactionBounds (f : ℝ → ℝ → ℂ → ℂ) (B L : ℝ) : Prop where
  bound_pos : 0 ≤ B
  lip_pos : 1 ≤ L
  continuous : Continuous (fun p : (ℝ × ℝ) × ℂ => f p.1.1 p.1.2 p.2)
  periodic : ∀ t, Function.Periodic (f t) (2 * π)
  bound : ∀ t x z, ‖f t x z‖ ≤ B
  lip : ∀ t x z w, ‖f t x z - f t x w‖ ≤ L * ‖z-w‖

variable {ξ C : ℝ → ℝ → ℝ} {g : ℂ → ℂ}

private theorem lip_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℂ → E} {D : ℝ} (hd : Differentiable ℝ f) (h : ∀ z, ‖fderiv ℝ f z‖ ≤ D) :
    ∀ z w, ‖f z - f w‖ ≤ D * ‖z-w‖ := by
  let d : ℝ≥0 := ⟨D,(norm_nonneg _).trans (h 0)⟩
  have hc : LipschitzWith d f := lipschitzWith_of_nnnorm_fderiv_le hd
    (fun z => NNReal.coe_le_coe.mp (h z))
  exact hc.norm_sub_le

theorem smoothReaction_bounds (hξ : BandKernel ξ)
    (hC : Continuous C.uncurry) (hp : ∀ t, Function.Periodic (C t) (2*π))
    {A : ℝ} (ha : ∀ t x, |C t x| ≤ A)
    (hg : ContDiff ℝ ∞ g) (hd : ∀ j : ℕ, ∃ B, ∀ z, ‖iteratedFDeriv ℝ j g z‖ ≤ B) :
    ∃ B L, ReactionBounds (smoothReaction ξ C g) B L := by
  obtain ⟨X,hX,hx⟩ := hξ.bounded
  obtain ⟨G,hG⟩ := hd 0
  obtain ⟨D,hD⟩ := hd 1
  obtain ⟨E,hE⟩ := hd 2
  simp only [norm_iteratedFDeriv_zero] at hG
  simp only [norm_iteratedFDeriv_one] at hD
  have hE' (z : ℂ) : ‖fderiv ℝ (fderiv ℝ g) z‖ ≤ E := by
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    exact hE z
  have hA := (abs_nonneg _).trans (ha 0 0)
  have hnG := (norm_nonneg _).trans (hG 0)
  have hnD := (norm_nonneg _).trans (hD 0)
  have hnE := (norm_nonneg (fderiv ℝ (fderiv ℝ g) 0)).trans (hE' 0)
  have hl := lip_deriv (hg.differentiable (by simp)) hD
  have hg' : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right (by simp)
  have hl' := lip_deriv (hg'.differentiable one_ne_zero) hE'
  refine ⟨X*G + A*(D*G), max 1 (X*D + A*(D*D + E*G)), by positivity,
    le_max_left .., ?_, ?_, ?_, ?_⟩
  · exact ((hξ.smooth.continuous.comp continuous_fst).smul (hg.continuous.comp continuous_snd)).sub
      ((hC.comp continuous_fst).smul
        ((hg'.clm_apply (hg.of_le (by simp))).continuous.comp continuous_snd))
  · intro t x
    funext z
    simp only [smoothReaction,hξ.periodic t x,hp t x]
  · intro t x z
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact add_le_add (mul_le_mul (hx t x) (hG z) (norm_nonneg _) hX.le)
      (mul_le_mul (ha t x) (((fderiv ℝ g z).le_of_opNorm_le (hD z) _).trans
        (mul_le_mul_of_nonneg_left (hG z) hnD)) (norm_nonneg _) hA)
  intro t x z w
  have hdiff : ‖fderiv ℝ g z (g z) - fderiv ℝ g w (g w)‖ ≤
      (D*D + E*G) * ‖z-w‖ := by
    rw [show fderiv ℝ g z (g z) - fderiv ℝ g w (g w) =
        fderiv ℝ g z (g z-g w) + (fderiv ℝ g z-fderiv ℝ g w) (g w) by
      rw [map_sub,sub_apply]; abel]
    refine (norm_add_le ..).trans ?_
    have h₁ := ((fderiv ℝ g z).le_of_opNorm_le (hD z) (g z-g w)).trans
      (mul_le_mul_of_nonneg_left (hl z w) hnD)
    have h₂ := ((fderiv ℝ g z-fderiv ℝ g w).le_of_opNorm_le (hl' z w) (g w)).trans
      (mul_le_mul_of_nonneg_left (hG w) (by positivity))
    exact (add_le_add h₁ h₂).trans_eq (by ring)
  rw [smoothReaction,smoothReaction,sub_sub_sub_comm,← smul_sub,← smul_sub]
  refine (norm_sub_le ..).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
  exact (add_le_add (mul_le_mul (hx t x) (hl z w) (norm_nonneg _) hX.le)
    (mul_le_mul (ha t x) hdiff (norm_nonneg _) hA)).trans
    ((le_of_eq (by ring : _ = (X*D + A*(D*D+E*G))*‖z-w‖)).trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _)))

end GPAM
