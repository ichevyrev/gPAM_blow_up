module

public import GPAM.Fourier
public import Mathlib.Analysis.Calculus.SmoothSeries

/-! Spectral estimates for the oscillatory error of the radial ansatz. -/

@[expose] public section
noncomputable section

open Real Filter Topology Set
namespace GPAM

def freq (j : ℕ) (m : ℤ) : ℝ := m * (2 : ℝ) ^ j + 1

theorem freq_abs_lower {j : ℕ} (hj : 2 ≤ j) {m : ℤ} (hm : m ≠ 0) :
    2 ^ j / 2 ≤ |freq j m| := by
  have hn : (4 : ℝ) ≤ 2 ^ j := by
    exact (by norm_num : (4 : ℝ) ≤ 2 ^ (2 : ℕ)).trans
      (pow_le_pow_right₀ (by norm_num) hj)
  have hl : (1 : ℝ) ≤ |(m : ℝ)| := by
    exact_mod_cast (show (1 : ℤ) ≤ |m| from Int.add_one_le_of_lt (abs_pos.mpr hm))
  have ha := mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ (2 : ℝ) ^ j)
  have hb := abs_sub (freq j m) 1
  rw [show freq j m - 1 = m * (2 : ℝ) ^ j by unfold freq; ring, abs_mul,
    abs_of_pos (by positivity : 0 < (2 : ℝ) ^ j), abs_one] at hb
  linarith

theorem freq_ne_zero {j : ℕ} (hj : 2 ≤ j) (m : ℤ) : freq j m ≠ 0 := by
  by_cases hm : m = 0
  · simp [hm, freq]
  exact abs_pos.mp ((by positivity : 0 < (2 : ℝ)^j / 2).trans_le (freq_abs_lower hj hm))

theorem freq_abs_upper (j : ℕ) {m : ℤ} (hm : m ≠ 0) :
    |freq j m| ≤ 2 * |(m : ℝ)| * (2 : ℝ) ^ j := by
  have hl : (1 : ℝ) ≤ |(m : ℝ)| := by
    exact_mod_cast (show (1 : ℤ) ≤ |m| from Int.add_one_le_of_lt (abs_pos.mpr hm))
  have hn : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_one, abs_of_pos (by positivity : 0 < (2 : ℝ)^j)]
  linarith [one_le_mul_of_one_le_of_one_le hl hn]

theorem direction_add (x y : ℝ) : direction (x + y) = direction x * direction y := by
  simp only [direction, circleMap, Complex.ofReal_add, Complex.ofReal_one, zero_add, one_mul,
    add_mul, Complex.exp_add]

theorem mode_periodic (j : ℕ) (m : ℤ) :
    Function.Periodic (fun x => direction (freq j m * x)) (2 * π) := by
  intro x
  have h := (periodic_circleMap 0 1).zsmul (m * (2 : ℤ)^j + 1) (freq j m * x)
  rw [zsmul_eq_mul, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_one] at h
  simp only [mul_add]
  exact h

theorem deriv_mode (k x : ℝ) :
    HasDerivAt (fun y => direction (k * y))
      (direction (k * x) * ((k : ℂ) * Complex.I)) x := by
  have h := (direction_hasDerivAt (k * x)).scomp x ((hasDerivAt_id' x).const_mul k)
  simpa only [Function.comp_def, mul_one, Complex.real_smul, mul_left_comm, mul_assoc] using h

/-- Only one shift, mn+1, is needed after identifying the plane with ℂ. -/
theorem forcing_fourier {F f c : ℝ → ℝ} (h : RealBump F f c) (j : ℕ) (x : ℝ) :
    HasSum (fun m => coeff (shape f) m * direction (freq j m * x))
      ((per f (2 ^ j * x) ^ 2 - 1 : ℝ) • direction x) := by
  have he := (hasSum_coeff h.shape_smooth (shape_periodic f) (2 ^ j * x)).mul_right
    (direction x)
  simp_rw [mul_assoc, ← direction_add] at he
  simpa only [freq, add_mul, one_mul, mul_assoc, shape, Complex.real_smul] using he

end GPAM
