module

public import GPAM.SecondLevel

/-!
# Combining the centered bounds

Each contribution is controlled in the same exponent. Quantitative continuity
in the derivative bounds for the two increments gives a common tail estimate.
-/

public section

namespace GPAM.RealBump

variable {F f c : ℝ → ℝ} (h : RealBump F f c) {p B A ε : ℝ}
include h

theorem assemble_level_bound (hp : 1 < p) (hp' : p < 4 / 3) (hB : 0 < B) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T : ℝ) (N : ℕ) (Q : ℝ → ℝ → ℝ),
      DerivativeBound (Q - truncW F N T) B →
      (∀ y, DerivativeBound (fun t _ => truncW F N T t y) A) →
      CenteredBound (secondLevel f c N T Q) (2 - 2 * p) C := by
  obtain ⟨D, hD, hd⟩ := h.truncation_bounds hp hp'
  obtain ⟨E, hE, he⟩ := h.frozen_bounds hp hp'
  refine ⟨D + E + 8 * B * D + 8 * A * D, by positivity, ?_⟩
  intro T N Q hQ hW
  rw [h.secondLevel_eq]
  obtain ⟨hξ, hZ⟩ := hd T N
  have hc := (h.smooth_truncNoise N T).continuous
  refine ((CenteredBound.sub ?_ ?_).add ?_).add ?_
  · exact CenteredBound.of_testBound (fun _ _ => (h.smooth_truncZ N T).continuous)
      (fun _ _ => hZ)
  · exact CenteredBound.of_testBound (fun _ y => h.continuous_frozenProduct N T y)
      (fun _ y => he T y N)
  · exact hξ.centered_increment hc (fun _ => hQ) hB hD.le hp
  · exact hξ.centered_increment hc hW hA hD.le hp

/-- A common tolerance and cutoff work for all terminal times, base points and tests. -/
theorem assemble_level_tail (hp : 1 < p) (hp' : p < 4 / 3)
    (hB : 0 < B) (hA : 0 < A) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∃ J : ℕ, ∀ T : ℝ, ∀ m ≥ J, ∀ n ≥ J, ∀ Q R : ℝ → ℝ → ℝ,
      DerivativeBound (Q - truncW F n T) B →
      DerivativeBound ((Q - truncW F n T) - (R - truncW F m T)) η →
      (∀ y, DerivativeBound (fun t _ => truncW F n T t y) A) →
      (∀ y, DerivativeBound (fun t _ => truncW F n T t y - truncW F m T t y) η) →
      CenteredBound (secondLevel f c n T Q - secondLevel f c m T R) (2 - 2 * p) ε := by
  obtain ⟨D, hD, hd⟩ := h.truncation_bounds hp hp'
  let K := 2 + 8 * B + 8 * A + 16 * D
  have hK : 0 < K := by unfold K; positivity
  let η := ε / K
  have hη : 0 < η := div_pos hε hK
  obtain ⟨I, hi⟩ := h.truncation_cauchy hp hp' hη
  obtain ⟨J, hj⟩ := h.frozen_cauchy hp hp' hη
  refine ⟨η, hη, max I J, ?_⟩
  intro T m hm n hn Q R hQ hQR hW hW'
  rw [h.secondLevel_sub_eq]
  obtain ⟨hmI, hmJ⟩ := max_le_iff.mp hm
  obtain ⟨hnI, hnJ⟩ := max_le_iff.mp hn
  obtain ⟨hξ, hZ⟩ := hi T m hmI n hnI
  have hc := (h.smooth_truncNoise n T).continuous
  have hc' := (h.smooth_truncNoise m T).continuous
  have he : η + η + (8 * B * η + 8 * η * D) + (8 * A * η + 8 * η * D) = ε := by
    calc
      _ = K * η := by unfold K; ring
      _ = ε := mul_div_cancel₀ _ hK.ne'
  refine CenteredBound.mono (((CenteredBound.sub ?_ ?_).add ?_).add ?_) he.le
  · exact CenteredBound.of_testBound
      (fun _ _ => (h.smooth_truncZ n T).continuous.sub (h.smooth_truncZ m T).continuous)
      (fun _ _ => hZ)
  · exact CenteredBound.of_testBound
      (fun _ y => (h.continuous_frozenProduct n T y).sub (h.continuous_frozenProduct m T y))
      (fun _ y => hj T y m hmJ n hnJ)
  · exact centered_increment_difference hξ (hd T m).1 hc hc'
      (fun _ => hQ) (fun _ => hQR) hB hη hD.le hη.le hp
  · exact centered_increment_difference hξ (hd T m).1 hc hc' hW hW' hA hη hD.le hη.le hp

end GPAM.RealBump
