module

public import GPAM.Frozen
public import GPAM.TermBounds

/-!
# Products of the potential at a fixed angle and the driver

At a common time, a driver mode can interact with at most two nonzero
potential modes, each within a factor two of its frequency. We keep the
angle of the potential fixed while testing the driver in the space variable.
-/

@[expose] public section
noncomputable section

open Real

namespace GPAM

def frozenMode (F f : ℝ → ℝ) (N : ℕ) (T y : ℝ) (j : ℕ) (t x : ℝ) : ℝ :=
  truncW F N T t y * noiseTerm f T j t x

private theorem mode_weight {j : ℕ} {T t : ℝ} (hj : modeCoeff 1 j T t ≠ 0) :
    weight j (logRadius T t) ≠ 0 := by
  intro hz
  unfold logRadius at hz
  exact hj (by simp [modeCoeff, hz])

private theorem mixed_coeff {D A m n a b v : ℝ} (hD : 0 < D) (hA : 0 < A)
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hmn : m ≤ 2 * n) (hnm : n ≤ 2 * m)
    (ha : |a| ≤ D * (m * (1 + log m) ^ 2)) (hb : |b| ≤ D * (n * (1 + log n) ^ 2))
    (hv : |v| ≤ A) :
    |a / m ^ 2 * v * b| ≤ 8 * D ^ 2 * A * (1 + log n) ^ 4 := by
  have hm' := zero_lt_one.trans_le hm
  have hn' := zero_lt_one.trans_le hn
  have hl := log_le_log hm' hmn
  rw [log_mul (by norm_num) hn'.ne'] at hl
  have hL : 1 + log m ≤ 2 * (1 + log n) := by
    linarith [log_nonneg hn, log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hL' := add_nonneg zero_le_one (log_nonneg hm)
  rw [abs_mul, abs_mul, abs_div, abs_of_nonneg (sq_nonneg m)]
  calc
    _ ≤ D * (m * (2 * (1 + log n)) ^ 2) / m ^ 2 * A * (D * (n * (1 + log n) ^ 2)) := by
      have ha' := ha.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hL' hL 2) hm'.le) hD.le)
      gcongr
    _ = 4 * D ^ 2 * A * (1 + log n) ^ 4 * (n / m) := by field_simp; ring
    _ ≤ 4 * D ^ 2 * A * (1 + log n) ^ 4 * 2 :=
      mul_le_mul_of_nonneg_left ((div_le_iff₀ hm').mpr hnm) (by positivity)
    _ = _ := by ring

/-- After cutoff `j+1` the product against mode `j` no longer changes. -/
theorem frozenMode_stable (F f : ℝ → ℝ) (T y : ℝ) {j N : ℕ} (hj : j + 1 ≤ N) :
    frozenMode F f N T y j = frozenMode F f (j + 1) T y j := by
  funext t x
  by_cases hz : modeCoeff 1 j T t = 0
  · simp [frozenMode, noiseTerm, hz]
  unfold frozenMode
  rw [truncW_eq_sum, truncW_eq_sum]
  congr 1
  symm
  apply Finset.sum_subset (Finset.Icc_subset_Icc le_rfl hj)
  intro k hk hk'
  have h : modeCoeff 1 k T t = 0 := by
    by_contra hn
    have hu := weight_index_of_ne_zero (mode_weight hn)
    have hv := weight_index_of_ne_zero (mode_weight hz)
    exact hk' (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, by omega⟩)
  simp [potentialTerm, h]

namespace RealBump

variable {F f c : ℝ → ℝ} (h : RealBump F f c)
include h

theorem continuous_frozenMode (N : ℕ) (T y : ℝ) {j : ℕ} (hj : 2 ≤ j) :
    Continuous (frozenMode F f N T y j).uncurry := by
  have hc : Continuous (fun z : ℝ × ℝ => (z.1, y)) := continuous_fst.prodMk continuous_const
  exact ((h.continuous_truncW N T).comp hc).mul (h.smooth_noiseTerm hj T).continuous

/-- The factor from the potential cancels the frequency in the driver amplitude. -/
theorem frozen_coefficient_bound :
    ∃ B : ℝ, 0 < B ∧ ∀ (N : ℕ) (T t y : ℝ) (j : ℕ), 2 ≤ j →
      |truncW F N T t y * modeCoeff 1 j T t| ≤ B * (1 + log ((2 : ℝ) ^ j)) ^ 4 := by
  obtain ⟨D, hD, hd⟩ := mode_amplitude_bounds
  obtain ⟨A, hA, ha⟩ := periodic_abs_bound two_pi_pos.ne' (per_periodic F)
    (per_smooth h.support_F h.smooth_F).continuous
  refine ⟨2 * (8 * D ^ 2 * A), by positivity, ?_⟩
  intro N T t y j hj
  by_cases hz : modeCoeff 1 j T t = 0
  · rw [hz, mul_zero, abs_zero]
    positivity
  let S := (Finset.Icc 2 N).filter fun i => weight i (logRadius T t) ≠ 0
  have he : truncW F N T t y = ∑ i ∈ S, potentialTerm F T i t y := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro i hi hni
    have hzero : modeCoeff 1 i T t = 0 :=
      by_contra fun hn => hni (Finset.mem_filter.mpr ⟨hi, mode_weight hn⟩)
    simp [potentialTerm, hzero]
  rw [he, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  let K := 8 * D ^ 2 * A * (1 + log ((2 : ℝ) ^ j)) ^ 4
  apply (Finset.sum_le_card_nsmul _ _ K ?_).trans
  · have hs : (S.card : ℝ) ≤ 2 := by exact_mod_cast card_weight_ne_zero_le _ (logRadius T t)
    rw [nsmul_eq_mul, mul_assoc (2 : ℝ)]
    exact mul_le_mul_of_nonneg_right hs (by unfold K; positivity)
  · intro i hi
    obtain ⟨hi', hw⟩ := Finset.mem_filter.mp hi
    have hi₀ := (Finset.mem_Icc.mp hi').1
    have hu := weight_index_of_ne_zero hw
    have hv := weight_index_of_ne_zero (mode_weight hz)
    have hpow {i j : ℕ} (hij : i ≤ j + 1) : (2 : ℝ) ^ i ≤ 2 * 2 ^ j := by
      rw [← pow_succ']
      exact pow_le_pow_right₀ one_le_two hij
    exact mixed_coeff hD hA (one_le_pow₀ one_le_two) (one_le_pow₀ one_le_two)
      (hpow (by omega)) (hpow (by omega)) (hd i hi₀ T t).1 (hd j hj T t).1 (ha _)

/-- Uniform in both the driver mode and the truncation of the potential. -/
theorem summable_frozen_bounds {p : ℝ} (hp : 1 < p) (hp' : p < 4 / 3) :
    ∃ M : ℕ → ℝ, Summable M ∧ (∀ j, 0 ≤ M j) ∧ ∀ (N : ℕ) (T y : ℝ) (j : ℕ), 2 ≤ j →
      TestBound (frozenMode F f N T y j) (2 - 2 * p) (M j) := by
  obtain ⟨B, hB, hb⟩ := h.frozen_coefficient_bound
  obtain ⟨C, hC, hc⟩ := h.first_test_bound
  let L (j : ℕ) := (1 + log ((2 : ℝ) ^ j)) ^ 4 * ((2 : ℝ) ^ j) ^ (2 - 2 * p)
  refine ⟨fun j => 2 * (B * (2 * C) * L j),
    ((summable_second_scale_tail hp).mul_left (B * (2 * C))).mul_left 2,
    fun j => by unfold L; positivity, ?_⟩
  intro N T y j hj
  apply testBound_of_slice
  intro ψ hψ δ hδ z t
  let n := (2 : ℝ) ^ j
  have hn : 0 < n := by positivity
  have hi := hc n δ hn hδ 2 zero_le_two _ (hψ.smooth_testSlice δ z) (hψ.compact_testSlice hδ z)
    (hψ.integral_testSlice hδ z) (hψ.integral_deriv_deriv_testSlice hδ z)
  have he (x : ℝ) : frozenMode F f N T y j t x * testSlice δ z ψ x =
      truncW F N T t y * modeCoeff 1 j T t * (per f (n * x) * testSlice δ z ψ x) := by
    unfold frozenMode noiseTerm n
    ring
  simp_rw [he, MeasureTheory.integral_const_mul]
  rw [abs_mul]
  have hmin : min 1 ((δ * n) ^ 2)⁻¹ ≤ min 1 (δ * n)⁻¹ := by
    rcases le_total (δ * n) 1 with hle | hge
    · exact le_min (min_le_left _ _) ((min_le_left _ _).trans
        (one_le_inv₀ (mul_pos hδ hn) |>.mpr hle))
    · apply min_le_min le_rfl
      simpa only [one_div] using one_div_le_one_div_of_le (mul_pos hδ hn)
        (by nlinarith : δ * n ≤ (δ * n) ^ 2)
  have hscale := second_scale_bound hn hδ hp hp'
  calc
    _ ≤ (B * (1 + log n) ^ 4) * (C * (2 / δ ^ 2) * min 1 (δ * n)⁻¹) :=
      mul_le_mul (hb N T t y j hj) (hi.trans (mul_le_mul_of_nonneg_left hmin (by positivity)))
        (abs_nonneg _) (by positivity)
    _ = B * C * (2 / δ ^ 2) * ((1 + log n) ^ 4 * min 1 (δ * n)⁻¹) := by ring
    _ ≤ B * C * (2 / δ ^ 2) * (δ ^ (2 - 2 * p) * L j) :=
      mul_le_mul_of_nonneg_left hscale (by positivity)
    _ = _ := by ring

end RealBump
end GPAM
