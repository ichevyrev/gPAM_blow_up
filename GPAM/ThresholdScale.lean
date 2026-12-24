module

public import GPAM.Distribution

/-!
# A single active wave near each dyadic radius

At the time `peak T j` the radius is `2^j`. Throughout the time interval
of the parabolic test with scale `2⁻ʲ`, the corresponding weight equals one.
-/

@[expose] public section
noncomputable section

open Real Set
namespace GPAM.Threshold

def peak (T : ℝ) (j : ℕ) : ℝ := T - ((j : ℝ) * log 2)⁻¹

def scale (j : ℕ) : ℝ := ((2 : ℝ) ^ j)⁻¹

theorem scale_pos (j : ℕ) : 0 < scale j := by unfold scale; positivity

theorem weight_one {j : ℕ} {y : ℝ} (hy : |y - j| ≤ 1 / 4) :
    weight j y = 1 := by
  obtain ⟨hl,hu⟩ := abs_le.mp hy
  have he : cutoffAngle (y - j) = π / 2 := by
    rw [cutoffAngle, smoothTransition.one_of_one_le (by linarith), mul_one]
  have hz : cutoffAngle (y - j - 1) = 0 := by
    rw [cutoffAngle, smoothTransition.zero_of_nonpos (by linarith), mul_zero]
  rw [weight, psi, he, hz, sin_pi_div_two, cos_zero, mul_one]

theorem weight_zero {i j : ℕ} {y : ℝ} (hy : |y - j| ≤ 1 / 4) (hi : i ≠ j) :
    weight i y = 0 := by
  obtain ⟨hl,hu⟩ := abs_le.mp hy
  rcases hi.lt_or_gt with h | h
  · have h' : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
    have he : cutoffAngle (y - i - 1) = π / 2 := by
      rw [cutoffAngle, smoothTransition.one_of_one_le (by linarith), mul_one]
    rw [weight, psi, he, cos_pi_div_two, mul_zero]
  · have h' : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
    have hz : cutoffAngle (y - i) = 0 := by
      rw [cutoffAngle, smoothTransition.zero_of_nonpos (by linarith), mul_zero]
    rw [weight, psi, hz, sin_zero, zero_mul]

theorem oscillation_one {T t : ℝ} {j : ℕ} (hj : 2 ≤ j) (hy : |logRadius T t - j| ≤ 1 / 4)
    (f : ℝ → ℝ) (x : ℝ) :
    oscillation f T t x = per f (2 ^ j * x) := by
  have hn : logRadius T t ≤ (↑(j + 1 : ℕ) : ℝ) := by
    push_cast
    linarith [(abs_le.mp hy).2]
  rw [oscillation_eq hn, wave, waves, Finset.sum_eq_single_of_mem j
    (Finset.mem_Icc.mpr ⟨hj, Nat.le_succ j⟩), weight_one hy, one_mul]
  exact fun i _ hi => by rw [weight_zero hy hi, zero_mul]

private theorem scale_bound {j : ℕ} (hj : 4 ≤ j) : (j : ℝ) * scale j ≤ 1 / 4 := by
  have hb : 4 * (j : ℝ) ≤ 2 ^ j := by
    induction j, hj using Nat.le_induction with
    | base => norm_num
    | succ j hj ih =>
      have hj' : 4 ≤ (j : ℝ) := by exact_mod_cast hj
      rw [pow_succ, Nat.cast_succ]
      linarith
  rw [scale, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

private theorem scale_sq {j : ℕ} (hj : 4 ≤ j) :
    ((j : ℝ) * log 2) ^ 2 * scale j ^ 2 ≤ log 2 / 8 := by
  have h := pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) (scale_pos j).le)
    (scale_bound hj) 2
  have hl := log_pos one_lt_two
  calc
    _ = ((j : ℝ) * scale j) ^ 2 * (log 2) ^ 2 := by ring
    _ ≤ (1 / 4 : ℝ) ^ 2 * log 2 := by
      apply mul_le_mul h _ (sq_nonneg _) (by norm_num)
      nlinarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    _ ≤ _ := by linarith

private theorem inverse_control {a d b L : ℝ} (hL : 0 < L) (ha : L ≤ a)
    (hb : |a⁻¹ - b| ≤ d) (hd : a ^ 2 * d ≤ L / 8) :
    0 < b ∧ |b⁻¹ - a| ≤ L / 4 := by
  have hap := hL.trans_le ha
  have hda : a * d ≤ 1 / 2 := by
    apply (mul_le_mul_iff_right₀ hap).mp
    nlinarith
  have hab : 1 / 2 ≤ a * b := by
    have h := mul_le_mul_of_nonneg_left (abs_le.mp hb).2 hap.le
    rw [mul_sub, mul_inv_cancel₀ hap.ne'] at h
    linarith
  have hbp : 0 < b := pos_of_mul_pos_right (by linarith : 0 < a * b) hap.le
  refine ⟨hbp, ?_⟩
  apply (mul_le_mul_iff_right₀ (mul_pos hap hbp)).mp
  calc
    _ = a ^ 2 * |a⁻¹ - b| := by
      rw [← abs_of_pos (mul_pos hap hbp), ← abs_mul, ← abs_of_pos (sq_pos_of_pos hap),
        ← abs_mul]
      congr 1
      field_simp
    _ ≤ a ^ 2 * d := mul_le_mul_of_nonneg_left hb (sq_nonneg _)
    _ ≤ _ := by nlinarith

theorem plateau {j : ℕ} (hj : 4 ≤ j) {T t : ℝ}
    (ht : t ∈ Icc (peak T j - scale j ^ 2) (peak T j + scale j ^ 2)) :
    t < T ∧ |logRadius T t - j| ≤ 1 / 4 := by
  have hL := log_pos one_lt_two
  have hj' : 1 ≤ (j : ℝ) := by exact_mod_cast (show 1 ≤ j by omega)
  have he : |((j : ℝ) * log 2)⁻¹ - (T - t)| ≤ scale j ^ 2 := by
    unfold peak at ht
    exact abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨hp,hq⟩ := inverse_control hL (le_mul_of_one_le_left hL.le hj') he (scale_sq hj)
  refine ⟨sub_pos.mp hp, ?_⟩
  rw [logRadius_eq, div_sub' hL.ne', abs_div, abs_of_pos hL, div_le_iff₀ hL]
  rw [mul_comm (log 2)]
  linarith

/-- A lower bound sufficient for failure at the critical exponent. -/
theorem amplitude_lower {j : ℕ} (hj : 4 ≤ j) {T t : ℝ}
    (ht : t ∈ Icc (peak T j - scale j ^ 2) (peak T j + scale j ^ 2)) :
    (2 : ℝ) ^ j * (((j : ℝ) * log 2) ^ 2 / 8) ≤ amplitude T t := by
  have hy := (plateau hj ht).2
  have hn := (weight_frequency_bounds (r := radius T t) (j := j) (radius_pos _ _)
    (by rw [show weight j (logb 2 (radius T t)) = 1 from weight_one hy]; norm_num)).2
  have hL := log_pos one_lt_two
  have hj' : 1 ≤ (j : ℝ) := by exact_mod_cast (show 1 ≤ j by omega)
  have hl := (abs_le.mp hy).1
  rw [logRadius_eq] at hl
  have he : (j : ℝ) * log 2 / 2 ≤ (T - t)⁻¹ := by
    have hi := (le_div_iff₀ hL).mp (show (j : ℝ) - 1 / 4 ≤ (T - t)⁻¹ / log 2 by linarith)
    nlinarith
  unfold amplitude
  calc
    _ = ((2 : ℝ) ^ j / 2) * (((j : ℝ) * log 2 / 2) ^ 2) := by ring
    _ ≤ _ := mul_le_mul (by linarith)
      ((pow_le_pow_left₀ (by positivity) he 2).trans (le_add_of_nonneg_left zero_le_one))
      (sq_nonneg _) (radius_pos _ _).le

end GPAM.Threshold
