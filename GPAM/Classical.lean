module

public import GPAM.Correction
public import GPAM.LocalData

/-!
# The classical equation before explosion

The finite truncations give jointly smooth, spatially periodic fields on
`t < T`. Along the prescribed profile the support separation kills the
deterministic subtraction, giving both forms of the equation in §§1–2.
-/

public section

open Real Filter
open scoped ContDiff Topology

namespace GPAM

theorem noise_periodic (f : ℝ → ℝ) (T t : ℝ) :
    Function.Periodic (noise f T t) (2 * π) := by
  intro x
  rw [noise, oscillation_periodic f T t x, noise]

theorem counterterm_periodic (c : ℝ → ℝ) (T t : ℝ) :
    Function.Periodic (counterterm c T t) (2 * π) := by
  intro x
  unfold counterterm subtraction
  rw [waves_periodic _ _ _ x]

namespace RealBump

variable {F f c : ℝ → ℝ} (h : RealBump F f c)
include h

theorem contDiffOn_noise (T : ℝ) :
    ContDiffOn ℝ ∞ (noise f T).uncurry {p | p.1 < T} := by
  intro p hp
  obtain ⟨N, hN⟩ := (h.truncations_local (p := p) (T := T) hp).exists
  exact ((h.smooth_truncNoise N T).contDiffAt.congr_of_eventuallyEq
    (hN.mono fun _ hq ↦ hq.1.symm)).contDiffWithinAt

theorem contDiffOn_counterterm (T : ℝ) :
    ContDiffOn ℝ ∞ (counterterm c T).uncurry {p | p.1 < T} := by
  intro p hp
  obtain ⟨N, hN⟩ := (h.truncations_local (p := p) (T := T) hp).exists
  exact ((h.smooth_truncCounterterm N T).contDiffAt.congr_of_eventuallyEq
    (hN.mono fun _ hq ↦ hq.2.2.1.symm)).contDiffWithinAt

variable {g : ℂ → ℂ} {T t x : ℝ}

/-- The subtraction vanishes wherever the coefficient is nonzero along the profile. -/
theorem counterterm_smul_coeff
    (hg : g (profile f T t x) = oscillation f T t x • direction x) :
    counterterm c T t x • g (profile f T t x) = 0 := by
  rw [hg, smul_smul, h.counterterm_mul_oscillation, zero_smul]

/-- Linearity of the Fréchet derivative gives the vanishing correction in (2). -/
theorem counterterm_smul_fderiv
    (hg : g (profile f T t x) = oscillation f T t x • direction x) :
    counterterm c T t x • (fderiv ℝ g (profile f T t x)) (g (profile f T t x)) = 0 := by
  rw [← map_smul, h.counterterm_smul_coeff hg, map_zero]

theorem heat_profile_eq_noise (ht : t < T) (hr : 4 ≤ radius T t)
    (hg : g (profile f T t x) = oscillation f T t x • direction x) :
    heat (profile f T) t x = noise f T t x • g (profile f T t x) := by
  rw [heat_profile h ht hr x, hg, noise, smul_smul, mul_assoc, sq]

/-- The classical renormalised equation with one scalar driver. -/
theorem classical_equation (ht : t < T) (hr : 4 ≤ radius T t)
    (hg : g (profile f T t x) = oscillation f T t x • direction x) :
    heat (profile f T) t x = noise f T t x • g (profile f T t x) -
      counterterm c T t x • (fderiv ℝ g (profile f T t x)) (g (profile f T t x)) := by
  rw [h.counterterm_smul_fderiv hg, sub_zero, h.heat_profile_eq_noise ht hr hg]

end RealBump

end GPAM
