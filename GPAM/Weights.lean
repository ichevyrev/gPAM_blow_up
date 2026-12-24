module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Smooth partition into neighbouring dyadic frequencies

The cutoff of §2.1 of `counterexample.tex` can be made from a smooth angle.
On each unit interval the two potentially nonzero translates are its cosine and sine.
-/

public section

noncomputable section

open scoped ContDiff
open Real

namespace GPAM

/-- An angle increasing from zero to a right angle between `-3/4` and `-1/4`. -/
@[expose] def cutoffAngle (x : ℝ) : ℝ := π / 2 * smoothTransition (2 * x + 3 / 2)

/-- The smooth cutoff ψ of the dyadic partition. -/
@[expose] def psi (x : ℝ) : ℝ := sin (cutoffAngle x) * cos (cutoffAngle (x - 1))

theorem contDiff_psi : ContDiff ℝ ∞ psi := by
  unfold psi cutoffAngle
  fun_prop

private theorem cutoffAngle_zero {x : ℝ} (hx : x ≤ -3 / 4) : cutoffAngle x = 0 := by
  rw [cutoffAngle, smoothTransition.zero_of_nonpos (by linarith), mul_zero]

private theorem cutoffAngle_eq_pi_div_two {x : ℝ} (hx : -1 / 4 ≤ x) :
    cutoffAngle x = π / 2 := by
  rw [cutoffAngle, smoothTransition.one_of_one_le (by linarith), mul_one]

private theorem cutoffAngle_mem (x : ℝ) : cutoffAngle x ∈ Set.Icc 0 (π / 2) := by
  refine ⟨mul_nonneg pi_div_two_pos.le (smoothTransition.nonneg _), ?_⟩
  exact mul_le_of_le_one_right pi_div_two_pos.le (smoothTransition.le_one _)

theorem psi_nonneg (x : ℝ) : 0 ≤ psi x := by
  apply mul_nonneg
  · exact sin_nonneg_of_nonneg_of_le_pi (cutoffAngle_mem x).1
      ((cutoffAngle_mem x).2.trans (half_le_self pi_pos.le))
  · exact cos_nonneg_of_mem_Icc ⟨(neg_nonpos.mpr pi_div_two_pos.le).trans
      (cutoffAngle_mem (x - 1)).1, (cutoffAngle_mem (x - 1)).2⟩

theorem psi_pos {x : ℝ} (hx : x ∈ Set.Icc (-1 / 2) (1 / 2)) : 0 < psi x := by
  apply mul_pos
  · apply sin_pos_of_pos_of_lt_pi
    · exact mul_pos pi_div_two_pos (smoothTransition.pos_of_pos (by linarith [hx.1]))
    · exact (cutoffAngle_mem x).2.trans_lt (half_lt_self pi_pos)
  · apply cos_pos_of_mem_Ioo
    refine ⟨(neg_lt_zero.mpr pi_div_two_pos).trans_le (cutoffAngle_mem (x - 1)).1, ?_⟩
    exact mul_lt_of_lt_one_right pi_div_two_pos
      (smoothTransition.lt_one_of_lt_one (by linarith [hx.2]))

private theorem support_psi_subset : Function.support psi ⊆ Set.Icc (-3 / 4) (3 / 4) := by
  intro x hx
  change psi x ≠ 0 at hx
  constructor
  · by_contra! h
    exact hx (by rw [psi, cutoffAngle_zero h.le, sin_zero, zero_mul])
  · by_contra! h
    exact hx (by rw [psi, cutoffAngle_eq_pi_div_two (x := x - 1) (by linarith),
      cos_pi_div_two, mul_zero])

theorem hasCompactSupport_psi : HasCompactSupport psi :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc support_psi_subset

theorem tsupport_psi_subset : tsupport psi ⊆ Set.Ioo (-1) 1 :=
  (closure_minimal support_psi_subset isClosed_Icc).trans
    (Set.Icc_subset_Ioo (by norm_num) (by norm_num))

theorem psi_mem_of_ne_zero {x : ℝ} (hx : psi x ≠ 0) : x ∈ Set.Ioo (-1) 1 :=
  tsupport_psi_subset (subset_closure (show x ∈ Function.support psi from hx))

/-- The two weights on one unit interval have squared sum one, including both endpoints. -/
theorem psi_sq_add_psi_sub_one_sq {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    psi x ^ 2 + psi (x - 1) ^ 2 = 1 := by
  rw [psi, psi, cutoffAngle_eq_pi_div_two (x := x) (by linarith [hx.1]),
    cutoffAngle_zero (x := x - 1 - 1) (by linarith [hx.2]), cos_zero, sin_pi_div_two,
    one_mul, mul_one, cos_sq_add_sin_sq]

theorem psi_index_of_ne_zero {y : ℝ} {k : ℤ} (hk : psi (y - k) ≠ 0) :
    k = ⌊y⌋ ∨ k = ⌊y⌋ + 1 := by
  obtain ⟨hl, hu⟩ := psi_mem_of_ne_zero hk
  have hlo : ⌊y⌋ < k + 1 := by
    exact_mod_cast (show (⌊y⌋ : ℝ) < k + 1 by linarith [Int.floor_le y])
  have hhi : k < ⌊y⌋ + 2 := by
    exact_mod_cast (show (k : ℝ) < ⌊y⌋ + 2 by linarith [Int.lt_floor_add_one y])
  omega

/-- Normalization over all integer translates. -/
theorem hasSum_psi_sq (y : ℝ) : HasSum (fun k : ℤ ↦ psi (y - k) ^ 2) 1 := by
  have h : ∑ k ∈ ({⌊y⌋, ⌊y⌋ + 1} : Finset ℤ), psi (y - k) ^ 2 = 1 := by
    rw [Finset.sum_pair (by omega), Int.cast_add, Int.cast_one, ← sub_sub]
    exact psi_sq_add_psi_sub_one_sq ⟨sub_nonneg.mpr (Int.floor_le y),
      by linarith [Int.lt_floor_add_one y]⟩
  refine h ▸ hasSum_sum_of_ne_finset_zero ?_
  intro k hk
  have hz : psi (y - k) = 0 := by
    by_contra hn
    exact hk (by simpa only [Finset.mem_insert, Finset.mem_singleton] using
      psi_index_of_ne_zero hn)
  rw [hz, zero_pow (by decide : 2 ≠ 0)]

theorem tsum_psi_sq (y : ℝ) : ∑' k : ℤ, psi (y - k) ^ 2 = 1 :=
  (hasSum_psi_sq y).tsum_eq

/-- The weight of frequency `2^j` at logarithmic radius `y = logb 2 r`. -/
@[expose] def weight (j : ℕ) (y : ℝ) : ℝ := psi (y - j)

theorem contDiff_weight (j : ℕ) : ContDiff ℝ ∞ (weight j) :=
  contDiff_psi.comp (contDiff_id.sub contDiff_const)

theorem weight_mem_of_ne_zero {j : ℕ} {y : ℝ} (hj : weight j y ≠ 0) :
    y - j ∈ Set.Ioo (-1) 1 := psi_mem_of_ne_zero hj

theorem weight_index_of_ne_zero {j : ℕ} {y : ℝ} (hj : weight j y ≠ 0) :
    j = ⌊y⌋₊ ∨ j = ⌊y⌋₊ + 1 := by
  have h := psi_index_of_ne_zero (y := y) (k := j) (by rwa [Int.cast_natCast])
  rw [← Int.floor_toNat]
  omega

theorem card_weight_ne_zero_le (s : Finset ℕ) (y : ℝ) :
    (s.filter fun j ↦ weight j y ≠ 0).card ≤ 2 := by
  have h : (s.filter fun j ↦ weight j y ≠ 0) ⊆ {⌊y⌋₊, ⌊y⌋₊ + 1} := by
    intro j hj
    simpa only [Finset.mem_insert, Finset.mem_singleton] using
      weight_index_of_ne_zero (Finset.mem_filter.mp hj).2
  exact (Finset.card_le_card h).trans_eq (Finset.card_pair (by omega))

theorem weight_adjacent {i j : ℕ} {y : ℝ} (hi : weight i y ≠ 0)
    (hj : weight j y ≠ 0) (hij : i < j) : j = i + 1 := by
  have hi' := weight_index_of_ne_zero hi
  have hj' := weight_index_of_ne_zero hj
  omega

theorem weight_eq_zero_of_lt {j N : ℕ} {y : ℝ} (hN : y ≤ N) (hj : N < j) :
    weight j y = 0 := by
  by_contra hn
  have h : j < N + 1 := by
    exact_mod_cast (show (j : ℝ) < N + 1 by linarith [(weight_mem_of_ne_zero hn).1])
  exact (Nat.not_lt_of_ge hj) h

/-- The truncation contains every active translate, also when `y = N`. -/
theorem sum_weight_sq {y : ℝ} {N : ℕ} (hy : 2 ≤ y) (hN : y ≤ N) :
    ∑ j ∈ Finset.Icc 2 N, weight j y ^ 2 = 1 := by
  have h := tsum_psi_sq y
  rw [tsum_eq_sum (s := (Finset.Icc 2 N).map Nat.castEmbedding) ?_, Finset.sum_map] at h
  · simpa only [Nat.castEmbedding_apply, Int.cast_natCast, weight] using h
  intro k hk
  have hz : psi (y - k) = 0 := by
    by_contra hn
    obtain ⟨hl, hu⟩ := psi_mem_of_ne_zero hn
    have hlo : 1 < k := by exact_mod_cast (show (1 : ℝ) < k by linarith)
    have hhi : k < (N : ℤ) + 1 := by
      exact_mod_cast (show (k : ℝ) < N + 1 by linarith)
    apply hk
    exact Finset.mem_map.mpr ⟨k.toNat, Finset.mem_Icc.mpr (by omega),
      Int.toNat_of_nonneg (by omega)⟩
  rw [hz, zero_pow (by decide : 2 ≠ 0)]

/-- Equation (partition) with a finite cutoff at any frequency at least `r`. -/
theorem sum_weight_sq_logb {r : ℝ} {N : ℕ} (hr : 4 ≤ r) (hN : r ≤ (2 : ℝ) ^ N) :
    ∑ j ∈ Finset.Icc 2 N, weight j (logb 2 r) ^ 2 = 1 := by
  have hb : (1 : ℝ) < 2 := by norm_num
  have hr' : 0 < r := by linarith
  apply sum_weight_sq
  · rw [le_logb_iff_rpow_le hb hr']
    norm_num
    exact hr
  · rw [logb_le_iff_le_rpow hb hr', rpow_natCast]
    exact hN

theorem weight_frequency_bounds {r : ℝ} {j : ℕ} (hr : 0 < r)
    (hj : weight j (logb 2 r) ≠ 0) : r / 2 < (2 : ℝ) ^ j ∧ (2 : ℝ) ^ j < 2 * r := by
  obtain ⟨hl, hu⟩ := weight_mem_of_ne_zero hj
  have hb : (1 : ℝ) < 2 := by norm_num
  have hp : (0 : ℝ) < 2 := by norm_num
  constructor
  · rw [← logb_lt_logb_iff hb (div_pos hr hp) (pow_pos hp j),
      logb_div hr.ne' hp.ne', logb_pow, logb_self_eq_one hb, mul_one]
    linarith
  · rw [← logb_lt_logb_iff hb (pow_pos hp j) (mul_pos hp hr),
      logb_mul hp.ne' hr.ne', logb_pow, logb_self_eq_one hb, mul_one]
    linarith

end GPAM
