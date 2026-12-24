module

public import GPAM.Holder
public import GPAM.FrozenTime
public import GPAM.TermBounds

/-!
# Parabolic Hölder control of the truncated potential

The spatial oscillation of a mode of frequency `n` costs `n^(2-p)` in the
Hölder seminorm. With its coefficient this gives the same summable sequence
as in the first testing estimate. The time derivative is summable separately.
-/

public section

open Real

namespace GPAM

variable {F f c : ℝ → ℝ} {p : ℝ}

private theorem holder_of_bounded_profile {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hF : Differentiable ℝ F) {A : ℝ} (hA : 0 ≤ A) (hb : ∀ x, |F x| ≤ A)
    (hd : ∀ x, |deriv F x| ≤ A) (x y : ℝ) :
    |F x - F y| ≤ 2 * A * |x - y| ^ a := by
  have hh : ParabolicHolder (fun _ x => F x) a (2 * A) :=
    ParabolicHolder.of_deriv ha ha' hA (fun _ => hb) (fun _ => differentiable_const _)
      (fun _ => hF) (fun _ _ => by simpa using hA) (fun _ => hd)
  simpa only [parabolicDist, sub_self, abs_zero, sqrt_zero, zero_add] using hh.holder 0 x 0 y

namespace RealBump

variable (h : RealBump F f c)
include h

theorem summable_potential_space (hp : 1 < p) (hp' : p < 4 / 3) :
    ∃ M : ℕ → ℝ, Summable M ∧ (∀ j, 0 ≤ M j) ∧ ∀ j : ℕ, 2 ≤ j → ∀ T t x y : ℝ,
      |potentialTerm F T j t x - potentialTerm F T j t y| ≤ M j * |x - y| ^ (2 - p) := by
  have hF := per_smooth h.support_F h.smooth_F
  obtain ⟨hd, hd'⟩ := contDiff_infty_iff_deriv.mp hF
  have hpF : Function.Periodic (deriv (per F)) (2 * π) := by
    rw [deriv_per h.support_F]
    exact per_periodic _
  obtain ⟨A, hA, ha⟩ := periodic_abs_bound two_pi_pos.ne' (per_periodic F) hF.continuous
  obtain ⟨B, _, hb⟩ := periodic_abs_bound two_pi_pos.ne' hpF hd'.continuous
  obtain ⟨D, hD, hd₀⟩ := mode_amplitude_bounds
  let C := 2 * max A B
  have hC : 0 < C := by unfold C; positivity
  have hspace (x y : ℝ) : |per F x - per F y| ≤ C * |x - y| ^ (2 - p) :=
    holder_of_bounded_profile (by linarith) (by linarith) hd (hA.le.trans (le_max_left _ _))
      (fun x => (ha x).trans (le_max_left _ _)) (fun x => (hb x).trans (le_max_right _ _)) x y
  let L (j : ℕ) := (1 + log ((2 : ℝ) ^ j)) ^ 2 * ((2 : ℝ) ^ j) ^ (1 - p)
  refine ⟨fun j => (D * C) * L j, (summable_first_scale_tail hp).mul_left (D * C),
    fun _ => by unfold L; positivity, ?_⟩
  intro j hj T t x y
  let n := (2 : ℝ) ^ j
  have hn : 0 < n := by positivity
  unfold potentialTerm
  rw [← mul_sub, abs_mul, abs_div, abs_of_nonneg (sq_nonneg ((2 : ℝ) ^ j))]
  calc
    _ ≤ D * (n * (1 + log n) ^ 2) / n ^ 2 * (C * |n * x - n * y| ^ (2 - p)) :=
      mul_le_mul (div_le_div_of_nonneg_right (hd₀ j hj T t).1 (sq_nonneg _))
        (hspace _ _) (abs_nonneg _) (by positivity)
    _ = _ := by
      have he : n ^ (2 - p) = n * n ^ (1 - p) := by
        rw [show (2 : ℝ) - p = 1 + (1 - p) by ring, rpow_add hn, rpow_one]
      rw [← mul_sub, abs_mul, abs_of_pos hn, mul_rpow hn.le (abs_nonneg _), he]
      change _ = D * C * ((1 + log n) ^ 2 * n ^ (1 - p)) * |x - y| ^ (2 - p)
      field_simp

theorem summable_potential_holder (hp : 1 < p) (hp' : p < 4 / 3) :
    ∃ M : ℕ → ℝ, Summable M ∧ (∀ j, 0 ≤ M j) ∧ ∀ j : ℕ, 2 ≤ j → ∀ T : ℝ,
      ParabolicHolder (potentialTerm F T j) (2 - p) (M j) := by
  obtain ⟨U, hU, hu, hb⟩ := h.potentialTerm_time_majorant 0
  obtain ⟨V, hV, hv, hs⟩ := h.summable_potential_space hp hp'
  obtain ⟨W, hW, hw, ht⟩ := h.potentialTerm_time_majorant 1
  refine ⟨fun j => 2 * (U j + V j + W j), ((hU.add hV).add hW).mul_left 2,
    fun j => mul_nonneg zero_le_two (add_nonneg (add_nonneg (hu j) (hv j)) (hw j)), ?_⟩
  intro j hj T
  apply ParabolicHolder.of_space_time (by linarith) (by linarith)
    (add_nonneg (add_nonneg (hu j) (hv j)) (hw j))
  · intro t x
    have h₀ := hb j hj T t x
    rw [iteratedDeriv_zero] at h₀
    exact h₀.trans (by linarith [hv j, hw j])
  · intro t x y _
    exact (hs j hj T t x y).trans
      (mul_le_mul_of_nonneg_right (by linarith [hu j, hw j]) (by positivity))
  · intro t s y
    have hd : Differentiable ℝ (fun r => potentialTerm F T j r y) :=
      (((contDiff_modeCoeff zero_lt_one hj T).differentiable (by simp)).div_const _).mul_const _
    refine abs_sub_le_of_bounded_deriv hd (fun r => ?_) t s
    have h₁ := ht j hj T r y
    rw [iteratedDeriv_one] at h₁
    exact h₁.trans (by linarith [hu j, hv j])

end RealBump
end GPAM
