module

public import GPAM.Regularity
public import GPAM.Classical
public import GPAM.Transfer

/-!
# A single scalar driver and a uniformly exploding planar solution

This is the classical part of the construction. All fields are explicit
except for the fixed, smooth state coefficient and the choice of start time.
The conclusion does not presume the existence of an admissible model.
-/

@[expose] public section
noncomputable section

open Real Filter Set Topology
open scoped ContDiff
namespace GPAM

variable {F f c : ℝ → ℝ}

theorem profile_shift (f : ℝ → ℝ) (T t s : ℝ) (he : T - t = 1 - s) :
    profile f T t = profile f 1 s := by
  have ha (j : ℕ) (k : ℝ) :
      decayResponse (modeCoeff 2 j T) k t = decayResponse (modeCoeff 2 j 1) k s := by
    unfold decayResponse
    have hh (u : ℝ) : modeCoeff 2 j T (t-u) = modeCoeff 2 j 1 (s-u) := by
      unfold modeCoeff amplitude radius
      simp only [show t-u < T ↔ s-u < 1 by constructor <;> intro <;> linarith,
        show T-(t-u) = 1-(s-u) by linarith]
    simp_rw [hh]
  have hr : radius T t = radius 1 s := by rw [radius, radius, he]
  funext x
  simp only [profile, radial, correction, finiteCorrection, logRadius, hr, layer, mode, ha]

theorem exists_coefficient (h : RealBump F f c) :
    ∃ (T : ℝ) (g : ℂ → ℂ), 0 < T ∧ ContDiff ℝ ∞ g ∧
      (∀ n : ℕ, ∃ C : ℝ, ∀ z, ‖iteratedFDeriv ℝ n g z‖ ≤ C) ∧
      ∀ t ∈ Ico 0 T, 4 ≤ radius T t ∧
        ∀ x : ℝ, g (profile f T t x) = oscillation f T t x • direction x := by
  obtain ⟨C, hC⟩ := correction_bounded h
  have he := h.eventually_exists_polar_coeff (v := Function.uncurry (correction f 1))
    (fun p hp => (correction_smooth h hp p.2).contDiffWithinAt)
    (fun t _ => correction_periodic f 1 t) ⟨C, fun t _ _ => hC 1 t⟩
    (fun n hn => by
      obtain ⟨D, hD, hd⟩ := correction_derivatives h n hn
      exact ⟨D, hD, hd 1⟩)
  obtain ⟨R, g, hg, hb, hi⟩ := he.exists
  obtain ⟨t₀, ht₀, hr⟩ := exists_radius_gt (max 4 (2 * R))
  refine ⟨1 - t₀, g, sub_pos.mpr ht₀, hg, hb, ?_⟩
  intro t ht
  have hs : t₀ + t ∈ Ico t₀ 1 := ⟨le_add_of_nonneg_right ht.1, by linarith [ht.2]⟩
  have hrad := hr (t₀ + t) hs
  have ht' : 1 - t₀ - t = 1 - (t₀ + t) := by ring
  have heq : radius (1 - t₀) t = radius 1 (t₀ + t) := by rw [radius, radius, ht']
  rw [heq, profile_shift _ _ _ _ ht']
  refine ⟨(le_max_left ..).trans hrad.le, fun x => ?_⟩
  unfold oscillation logRadius
  rw [heq]
  exact hi _ hs.2 ((le_max_right ..).trans hrad.le) x

/-- All conclusions refer to the same explicit fields, on the cover of the
circle with period 2π. The term of order zero in `bounded` controls g itself. -/
structure ClassicalBlowup (F f c : ℝ → ℝ) (T : ℝ) (g : ℂ → ℂ) : Prop where
  data : RealBump F f c
  time_pos : 0 < T
  smooth : ContDiff ℝ ∞ g
  bounded : ∀ n : ℕ, ∃ C : ℝ, ∀ z, ‖iteratedFDeriv ℝ n g z‖ ≤ C
  smooth_initial : ContDiff ℝ ∞ (profile f T 0)
  periodic : ∀ t, Function.Periodic (profile f T t) (2 * π)
  periodic_noise : ∀ t, Function.Periodic (noise f T t) (2 * π)
  smooth_profile : ContDiffOn ℝ ∞ (profile f T).uncurry {p | p.1 < T}
  smooth_noise : ContDiffOn ℝ ∞ (noise f T).uncurry {p | p.1 < T}
  smooth_subtraction : ContDiffOn ℝ ∞ (counterterm c T).uncurry {p | p.1 < T}
  coefficient : ∀ t ∈ Ico 0 T, ∀ x, g (profile f T t x) = oscillation f T t x • direction x
  cancellation : ∀ t ∈ Ico 0 T, ∀ x, counterterm c T t x • g (profile f T t x) = 0
  equation : ∀ t ∈ Ico 0 T, ∀ x, heat (profile f T) t x = noise f T t x • g (profile f T t x)
  renormalised : ∀ t ∈ Ico 0 T, ∀ x, heat (profile f T) t x =
    noise f T t x • g (profile f T t x) -
    counterterm c T t x • fderiv ℝ g (profile f T t x) (g (profile f T t x))
  remainder : ∃ C : ℝ, ∀ t ∈ Ico 0 T, ∀ x, ‖profile f T t x - radial T t x‖ ≤ C
  explosion : ∀ M : ℝ, ∀ᶠ t in 𝓝[<] T, ∀ x, M < ‖profile f T t x‖
  maximal : ∀ x : ℝ, ¬ ∃ w : ℝ → ℂ, ContinuousWithinAt w (Iio T) T ∧
    ∀ᶠ t in 𝓝[<] T, w t = profile f T t x

theorem RealBump.classical_blowup (h : RealBump F f c) :
    ∃ T g, ClassicalBlowup F f c T g := by
  obtain ⟨T, g, ht, hg, hb, hi⟩ := exists_coefficient h
  obtain ⟨C, hC⟩ := correction_bounded h
  have hv : ∀ t ∈ Ico 0 T, ∀ x, ‖correction f T t x‖ ≤ C := fun t _ => hC T t
  refine ⟨T, g, h, ht, hg, hb, profile_smooth_space h ht, profile_periodic f T,
    noise_periodic f T, fun p hp => (profile_smooth h hp p.2).contDiffWithinAt,
    h.contDiffOn_noise T, h.contDiffOn_counterterm T, fun t h₁ => (hi t h₁).2,
    fun t h₁ x => h.counterterm_smul_coeff ((hi t h₁).2 x),
    fun t h₁ x => h.heat_profile_eq_noise h₁.2 (hi t h₁).1 ((hi t h₁).2 x),
    fun t h₁ x => h.classical_equation h₁.2 (hi t h₁).1 ((hi t h₁).2 x),
    ⟨C, ?_⟩, uniform_explosion ht hv, no_continuation ht hv⟩
  intro t h₁ x
  rw [profile, add_sub_cancel_left]
  exact hv t h₁ x

/-- Unconditional existence of the classical example in §2. -/
theorem exists_classical_blowup : ∃ F f c T g, ClassicalBlowup F f c T g := by
  obtain ⟨F, f, c, h⟩ := exists_realBump
  exact ⟨F, f, c, h.classical_blowup⟩

end GPAM
