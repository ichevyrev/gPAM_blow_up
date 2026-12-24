module

public import GPAM.Periodic
public import GPAM.Normalization

/-!
# A bounded primitive for the centered product

The cancellation of the spatial mean in §2.1 gives the periodic primitive used
to integrate by parts in the estimate of `Z` in §3 of `counterexample.tex`.
-/

public section

open Real
open scoped ContDiff

namespace GPAM

theorem periodic_abs_bound {g : ℝ → ℝ} {T : ℝ} (hT : T ≠ 0)
    (hp : Function.Periodic g T) (hg : Continuous g) :
    ∃ C : ℝ, 0 < C ∧ ∀ x, |g x| ≤ C := by
  obtain ⟨C, hC, h⟩ := (hp.isBounded_of_continuous hT hg).exists_pos_norm_le
  exact ⟨C, hC, fun x => by simpa only [Real.norm_eq_abs] using h (g x) ⟨x, rfl⟩⟩

/-- Integrating from zero gives a periodic primitive because the mean vanishes. -/
theorem exists_bounded_periodic_primitive {g : ℝ → ℝ} {T : ℝ} (hT : T ≠ 0)
    (hp : Function.Periodic g T) (hg : ContDiff ℝ ∞ g) (hz : (∫ x in (0 : ℝ)..T, g x) = 0) :
    ∃ G : ℝ → ℝ, ContDiff ℝ ∞ G ∧ Function.Periodic G T ∧
      (∀ x, HasDerivAt G (g x) x) ∧ ∃ C : ℝ, 0 < C ∧ ∀ x, |G x| ≤ C := by
  let G (x : ℝ) := ∫ y in (0 : ℝ)..x, g y
  have hd : ∀ x, HasDerivAt G (g x) x := fun x =>
    intervalIntegral.integral_hasDerivAt_right (hg.continuous.intervalIntegrable _ _)
      hg.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuous.continuousAt
  have hs : ContDiff ℝ ∞ G := by
    refine contDiff_infty_iff_deriv.mpr ⟨fun x => (hd x).differentiableAt, ?_⟩
    rwa [show deriv G = g from funext fun x => (hd x).deriv]
  have hper : Function.Periodic G T := by
    intro x
    unfold G
    rw [hp.intervalIntegral_add_eq_add 0 x (fun _ _ => hg.continuous.intervalIntegrable _ _),
      zero_add, hz, add_zero]
  exact ⟨G, hs, hper, hd, periodic_abs_bound hT hper hs.continuous⟩

namespace RealBump

variable {F f c : ℝ → ℝ} (h : RealBump F f c)
include h

theorem smooth_per_Ff_sub_c : ContDiff ℝ ∞ (per (fun u => F u * f u - c u)) :=
  ((per_smooth h.support_F h.smooth_F).mul
    (per_smooth h.support_f h.smooth_f)).sub (per_smooth h.support_c h.smooth_c)

theorem integral_per_Ff_sub_c :
    (∫ x in (0 : ℝ)..2 * π, per (fun u => F u * f u - c u) x) = 0 := by
  refine (intervalIntegral.integral_congr ?_).trans h.integral_Ff_sub_c
  intro x hx
  change per F x * per f x - per c x = _
  rw [per_eqOn h.support_F hx, per_eqOn h.support_f hx, per_eqOn h.support_c hx]

/-- The periodic primitive for a single wave of the centered second level. -/
theorem exists_primitive :
    ∃ G : ℝ → ℝ, ContDiff ℝ ∞ G ∧ Function.Periodic G (2 * π) ∧
      (∀ x, HasDerivAt G (per F x * per f x - per c x) x) ∧
        ∃ C : ℝ, 0 < C ∧ ∀ x, |G x| ≤ C :=
  exists_bounded_periodic_primitive two_pi_pos.ne' (per_periodic fun u => F u * f u - c u)
    h.smooth_per_Ff_sub_c h.integral_per_Ff_sub_c

end RealBump
end GPAM
