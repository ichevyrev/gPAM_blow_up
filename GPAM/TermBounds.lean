module

public import GPAM.Truncation
public import GPAM.Spacetime

/-!
# Summable bounds for the individual space-time pairings

Combining the time coefficient estimate with the weighted spatial estimates
gives a common summable majorant, uniform in the explosion time.
-/

public section

open Real MeasureTheory

namespace GPAM

variable {F f c : ℝ → ℝ} {p : ℝ}

/-- The two amplitudes in the truncated driver and centered product. -/
theorem mode_amplitude_bounds :
    ∃ D : ℝ, 0 < D ∧ ∀ j : ℕ, 2 ≤ j → ∀ T t : ℝ,
      let n := (2 : ℝ) ^ j
      |modeCoeff 1 j T t| ≤ D * (n * (1 + log n) ^ 2) ∧
      |modeCoeff 1 j T t ^ 2 / n ^ 2| ≤ D * (1 + log n) ^ 4 := by
  obtain ⟨A, hA, ha⟩ := modeCoeff_deriv_bound (k := 1) zero_lt_one 0
  refine ⟨max A (A ^ 2), hA.trans_le (le_max_left _ _), ?_⟩
  intro j hj T t
  let n := (2 : ℝ) ^ j
  have hn : 0 < n := by positivity
  have h₁ : |modeCoeff 1 j T t| ≤ A * (n * (1 + log n) ^ 2) := by
    simpa only [iteratedDeriv_zero, mul_assoc] using ha j hj T t
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) h₁ 2
  rw [sq_abs] at h₂
  refine ⟨h₁.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)), ?_⟩
  rw [abs_of_nonneg (by positivity)]
  calc
    _ ≤ (A * (n * (1 + log n) ^ 2)) ^ 2 / n ^ 2 :=
      div_le_div_of_nonneg_right h₂ (sq_nonneg _)
    _ = A ^ 2 * (1 + log n) ^ 4 := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

theorem apply_amplitude_bound {a w D B R : ℝ} {g ψ : ℝ → ℝ} (hD : 0 < D)
    (hw : |w| ≤ D * a) (hI : a * |∫ x, g x * ψ x| ≤ B * R) :
    |∫ x, w * g x * ψ x| ≤ D * B * R := by
  simp_rw [mul_assoc w, integral_const_mul, abs_mul]
  calc
    _ ≤ D * a * |∫ x, g x * ψ x| := mul_le_mul_of_nonneg_right hw (abs_nonneg _)
    _ = D * (a * |∫ x, g x * ψ x|) := mul_assoc _ _ _
    _ ≤ D * (B * R) := mul_le_mul_of_nonneg_left hI hD.le
    _ = _ := (mul_assoc _ _ _).symm

namespace RealBump

variable (h : RealBump F f c)
include h

/-- A common summable sequence for the two spatial slice estimates. -/
theorem summable_pairing_bounds (hp : 1 < p) (hp' : p < 4 / 3) :
    ∃ M : ℕ → ℝ, Summable M ∧ (∀ j, 0 ≤ M j) ∧ ∀ j, PairingBound F f c p (M j) j := by
  obtain ⟨B, hB, hb⟩ := h.pairing_bound_of_scale_bounds
  let u (j : ℕ) := (1 + log ((2 : ℝ) ^ j)) ^ 2 * ((2 : ℝ) ^ j) ^ (1 - p)
  let v (j : ℕ) := (1 + log ((2 : ℝ) ^ j)) ^ 4 * ((2 : ℝ) ^ j) ^ (2 - 2 * p)
  have hu (j : ℕ) : 0 ≤ u j := by unfold u; positivity
  have hv (j : ℕ) : 0 ≤ v j := by unfold v; positivity
  refine ⟨fun j => B * (u j + v j),
    ((summable_first_scale_tail hp).add (summable_second_scale_tail hp)).mul_left B,
    fun j => mul_nonneg hB.le (add_nonneg (hu j) (hv j)), ?_⟩
  intro j
  apply hb p (u j + v j) j
  intro δ hδ
  have hn : 0 < (2 : ℝ) ^ j := by positivity
  exact ⟨(first_scale_bound hn hδ hp hp').trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hv j)) (by positivity)),
    (second_scale_bound hn hδ hp hp').trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (hu j)) (by positivity))⟩

/-- Each space-time mode is tested against every unit test, including those
whose supports cross the explosion time. -/
theorem summable_term_bounds (hp : 1 < p) (hp' : p < 4 / 3) :
    ∃ M : ℕ → ℝ, Summable M ∧ (∀ j, 0 ≤ M j) ∧ ∀ j : ℕ, 2 ≤ j → ∀ T : ℝ,
      TestBound (noiseTerm f T j) (-p) (M j) ∧
      TestBound (zTerm F f c T j) (2 - 2 * p) (M j) := by
  obtain ⟨D, hD, hd⟩ := mode_amplitude_bounds
  obtain ⟨M, hM, hm, hb⟩ := h.summable_pairing_bounds hp hp'
  refine ⟨fun j => 2 * (D * M j), (hM.mul_left D).mul_left 2,
    fun j => mul_nonneg zero_le_two (mul_nonneg hD.le (hm j)), ?_⟩
  intro j hj T
  constructor
  · apply testBound_of_slice
    intro ψ hψ δ hδ y t
    unfold noiseTerm
    have hi := (hb j δ hδ y ψ hψ).1
    rw [mul_assoc (M j)] at hi
    rw [mul_assoc (D * M j)]
    exact apply_amplitude_bound hD (hd j hj T t).1 hi
  · apply testBound_of_slice
    intro ψ hψ δ hδ y t
    unfold zTerm
    have hi := (hb j δ hδ y ψ hψ).2
    rw [mul_assoc (M j)] at hi
    rw [mul_assoc (D * M j)]
    exact apply_amplitude_bound hD (hd j hj T t).2 hi

end RealBump
end GPAM
