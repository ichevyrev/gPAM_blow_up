module

public import GPAM.Oscillation
public import GPAM.Time

/-!
# Summing the positive-order derivative estimates

In the correction estimate in §2.2, every frequency below the active pair
is at most twice the current radius. The number of dyadic terms costs one
additional power of the logarithm, also at derivative order one.
-/

public section

open Real Set Filter Topology

namespace GPAM

theorem exists_radius_gt (R : ℝ) :
    ∃ t₀ : ℝ, t₀ < 1 ∧ ∀ t ∈ Ico t₀ 1, R < radius 1 t := by
  obtain ⟨t₀, ht₀, h⟩ := mem_nhdsLT_iff_exists_Ico_subset.mp
    ((radius_tendsto 1).eventually (eventually_gt_atTop R))
  exact ⟨t₀, ht₀, fun _ ht ↦ h ht⟩

private theorem dyadic_derivative_term {n j : ℕ} (hn : 1 ≤ n) {r : ℝ}
    (hr : 1 ≤ r) (hj : (2 : ℝ) ^ j ≤ 2 * r) :
    ((2 : ℝ) ^ j) ^ n / (2 : ℝ) ^ j * (1 + log ((2 : ℝ) ^ j)) ^ (2 * n + 2) ≤
      (2 * r) ^ (n - 1) * (2 * (1 + log r)) ^ (2 * n + 2) := by
  have ht : (1 : ℝ) < 2 := by norm_num
  have hp := zero_lt_one.trans ht
  have hr' := zero_lt_one.trans_le hr
  have hlog := log_le_log (pow_pos hp _) hj
  rw [log_mul hp.ne' hr'.ne'] at hlog
  have hle : 1 + log ((2 : ℝ) ^ j) ≤ 2 * (1 + log r) := by
    linarith [log_nonneg hr, log_le_sub_one_of_pos hp]
  have hpow : ((2 : ℝ) ^ j) ^ n / (2 : ℝ) ^ j = ((2 : ℝ) ^ j) ^ (n - 1) := by
    rw [div_eq_iff (pow_pos hp _).ne', ← pow_succ, Nat.sub_add_cancel hn]
  rw [hpow]
  have hpos := log_nonneg (one_le_pow₀ ht.le (n := j))
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) hj _)
    (pow_le_pow_left₀ (by positivity) hle _) (by positivity) (by positivity)

/-- A single dyadic cutoff works for the past and for the estimate at the
current time. The constant depends only on the derivative order. -/
theorem dyadic_derivative_sum (n : ℕ) (hn : 1 ≤ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ T t : ℝ, t < T → 4 < radius T t →
      ∃ N : ℕ, logRadius T t < (N : ℝ) ∧
        (∑ j ∈ Finset.Icc 2 N, ((2 : ℝ) ^ j) ^ n / (2 : ℝ) ^ j *
          (1 + log ((2 : ℝ) ^ j)) ^ (2 * n + 2)) ≤
        C * radius T t ^ (n - 1) * (1 + log (radius T t)) ^ (2 * n + 3) := by
  have ht : (1 : ℝ) < 2 := by norm_num
  have hl := log_pos ht
  refine ⟨(log 2)⁻¹ * 2 ^ (n - 1) * 2 ^ (2 * n + 2), by positivity, ?_⟩
  intro T t htT hr
  let r := radius T t
  let m := ⌊logRadius T t⌋₊
  have hr' : 1 ≤ r := by change 1 ≤ radius T t; linarith
  have hpos : 0 < r := radius_pos T t
  have hlog : 0 < log r := by
    rw [show r = exp ((T - t)⁻¹) from rfl, log_exp]
    exact inv_pos.mpr (sub_pos.mpr htT)
  have hm : (m : ℝ) ≤ logb 2 r := Nat.floor_le (logb_nonneg ht hr')
  have hp : (2 : ℝ) ^ m ≤ r := by
    simpa only [rpow_natCast] using (le_logb_iff_rpow_le ht hpos).mp hm
  have hcard : (m : ℝ) ≤ (1 + log r) * (log 2)⁻¹ := by
    rw [← div_eq_mul_inv]
    exact hm.trans (div_le_div_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hl.le)
  refine ⟨m + 1, ?_, ?_⟩
  · rw [Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one _
  apply (Finset.sum_le_card_nsmul _ _
    ((2 * r) ^ (n - 1) * (2 * (1 + log r)) ^ (2 * n + 2)) ?_).trans
  · rw [Nat.card_Icc, show m + 1 + 1 - 2 = m by omega, nsmul_eq_mul]
    apply (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq
    change _ = _ * r ^ (n - 1) * (1 + log r) ^ (2 * n + 3)
    rw [mul_pow, mul_pow, show 2 * n + 3 = 2 * n + 2 + 1 by omega, pow_succ _ (2 * n + 2)]
    ring
  · intro j hj
    apply dyadic_derivative_term hn hr'
    apply (pow_le_pow_right₀ ht.le (Finset.mem_Icc.mp hj).2).trans
    rw [pow_succ, mul_comm]
    exact mul_le_mul_of_nonneg_left hp (by norm_num)

end GPAM
