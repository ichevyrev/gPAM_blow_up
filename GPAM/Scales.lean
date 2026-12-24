module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Scalar bounds for the two test estimates

In §3 of `counterexample.tex` the pointwise minimum interpolates the direct
estimate with one or two integrations by parts. The normalized factors are
summable on dyadic frequencies, so a single tail cutoff works for every scale.
-/

public section

open Real Filter

namespace GPAM

private theorem min_one_inv_pow_le_rpow {x a : ℝ} (k : ℕ) (hx : 0 < x)
    (hlo : -(k : ℝ) ≤ a) (hhi : a ≤ 0) : min 1 (x ^ k)⁻¹ ≤ x ^ a := by
  rcases le_total x 1 with h | h
  · exact (min_le_left _ _).trans (one_le_rpow_of_pos_of_le_one_of_nonpos hx h hhi)
  · apply (min_le_right _ _).trans
    rw [← rpow_natCast, ← rpow_neg hx.le]
    exact rpow_le_rpow_of_exponent_le h hlo

/-- Scalar bound after two spatial integrations by parts in the estimate for ξ. -/
theorem first_scale_bound {n δ p : ℝ} (hn : 0 < n) (hδ : 0 < δ)
    (hp : 1 < p) (hp' : p < 4 / 3) :
    n * (1 + log n) ^ 2 * min 1 ((δ * n) ^ 2)⁻¹ ≤
      δ ^ (-p) * ((1 + log n) ^ 2 * n ^ (1 - p)) := by
  calc
    _ ≤ n * (1 + log n) ^ 2 * (δ * n) ^ (-p) := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hn.le (sq_nonneg _))
      exact min_one_inv_pow_le_rpow 2 (mul_pos hδ hn) (by norm_num; linarith) (by linarith)
    _ = _ := by
      rw [mul_rpow hδ.le hn.le, sub_eq_add_neg, rpow_add hn, rpow_one]
      ring

/-- Scalar bound after one spatial integration by parts in the estimate for Z. -/
theorem second_scale_bound {n δ p : ℝ} (hn : 0 < n) (hδ : 0 < δ)
    (hp : 1 < p) (hp' : p < 4 / 3) :
    (1 + log n) ^ 4 * min 1 (δ * n)⁻¹ ≤
      δ ^ (2 - 2 * p) * ((1 + log n) ^ 4 * n ^ (2 - 2 * p)) := by
  calc
    _ ≤ (1 + log n) ^ 4 * (δ * n) ^ (2 - 2 * p) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa only [pow_one] using min_one_inv_pow_le_rpow (a := 2 - 2 * p) 1
        (mul_pos hδ hn) (by norm_num; linarith) (by linarith)
    _ = _ := by rw [mul_rpow hδ.le hn.le, mul_left_comm]

/-- Every negative power of the frequency beats every fixed power of its log
on the dyadic sequence. -/
theorem summable_dyadic_log_pow_mul_rpow (k : ℕ) {a : ℝ} (ha : a < 0) :
    Summable (fun j : ℕ ↦ (1 + log ((2 : ℝ) ^ j)) ^ k * ((2 : ℝ) ^ j) ^ a) := by
  have ht : (1 : ℝ) < 2 := by norm_num
  have hq : 0 < (2 : ℝ) ^ a := rpow_pos_of_pos (by norm_num) _
  have hq' : ‖(2 : ℝ) ^ a‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos hq]
    exact rpow_lt_one_of_one_lt_of_neg ht ha
  have hs := (summable_pow_mul_geometric_of_norm_lt_one k hq').mul_left ((2 : ℝ) ^ k)
  apply Summable.of_norm_bounded_eventually hs
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_ge_atTop 1] with j hj
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hlog : 0 ≤ log ((2 : ℝ) ^ j) := log_nonneg (one_le_pow₀ ht.le)
  have hle : 1 + log ((2 : ℝ) ^ j) ≤ 2 * j := by
    rw [log_pow]
    linarith [mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2))
      (Nat.cast_nonneg (α := ℝ) j)]
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), ← rpow_pow_comm (by norm_num),
    ← mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hle k) (pow_nonneg hq.le j)

theorem summable_first_scale_tail {p : ℝ} (hp : 1 < p) :
    Summable (fun j : ℕ ↦ (1 + log ((2 : ℝ) ^ j)) ^ 2 * ((2 : ℝ) ^ j) ^ (1 - p)) :=
  summable_dyadic_log_pow_mul_rpow 2 (by linarith)

theorem summable_second_scale_tail {p : ℝ} (hp : 1 < p) :
    Summable (fun j : ℕ ↦ (1 + log ((2 : ℝ) ^ j)) ^ 4 * ((2 : ℝ) ^ j) ^ (2 - 2 * p)) :=
  summable_dyadic_log_pow_mul_rpow 4 (by linarith)

end GPAM
