module

public import GPAM.FrozenBounds
public import GPAM.SpatialTests

/-!
# Spatial testing of the potential frozen at an angle

The temporal support of each frequency of the driver permits only the
corresponding frequency and its two neighbours in the frozen factor.
-/

@[expose] public section
noncomputable section

open Real MeasureTheory

namespace GPAM.Six

variable {F f c : ℝ → ℝ} {β : ℝ}

private theorem integral_of_slice {u φ : ℝ → ℝ} {δ : ℝ} (hu : Continuous u)
    (hφ : UnitSlice φ) (hδ : 0 < δ) (y : ℝ) :
    Integrable fun x => u x * spatialTest δ y φ x := by
  rw [spatialTest_eq hδ]
  exact Continuous.integrable_of_hasCompactSupport
    (hu.mul (continuous_const.mul (hφ.smooth_testSlice δ y).continuous))
    (hφ.compact_testSlice hδ y).mul_left.mul_left

theorem spatialPair_sub {u v : ℝ → ℝ → ℝ} {φ : ℝ → ℝ} {δ : ℝ}
    (hu : Continuous u.uncurry) (hv : Continuous v.uncurry)
    (hφ : UnitSlice φ) (hδ : 0 < δ) (t y : ℝ) :
    spatialPair ((u - v) t) φ δ y = spatialPair (u t) φ δ y - spatialPair (v t) φ δ y := by
  simp only [spatialPair, Pi.sub_apply, sub_mul]
  exact integral_sub
    (integral_of_slice (u := u t) (hu.comp (continuous_const.prodMk continuous_id)) hφ hδ y)
    (integral_of_slice (u := v t) (hv.comp (continuous_const.prodMk continuous_id)) hφ hδ y)

private theorem pair_sum {u : ℕ → ℝ → ℝ → ℝ} {S : Finset ℕ} {φ : ℝ → ℝ} {δ : ℝ}
    (hu : ∀ j ∈ S, Continuous (u j).uncurry)
    (hφ : UnitSlice φ) (hδ : 0 < δ) (t y : ℝ) :
    spatialPair (fun x => ∑ j ∈ S, u j t x) φ δ y = ∑ j ∈ S, spatialPair (u j t) φ δ y := by
  simp only [spatialPair, Finset.sum_mul]
  exact integral_finsetSum S fun j hj => integral_of_slice (u := u j t)
    ((hu j hj).comp (continuous_const.prodMk continuous_id)) hφ hδ y

/-- The factor evaluated at the frozen angle is independent of the test
variable. At active frequencies it cancels the growth of the driver. -/
theorem spatial_frozen_modes (h : RealBump F f c) (hb : 1 < β) (hb' : β < 4 / 3) :
    ∃ M : ℕ → ℝ, Summable M ∧ (∀ j, 0 ≤ M j) ∧ ∀ (N : ℕ) (T y : ℝ) (j : ℕ), 2 ≤ j →
      SpatialBound (frozenMode F f N T y j) (2 - 2 * β) (M j) := by
  obtain ⟨B, hB, hcoef⟩ := h.frozen_coefficient_bound
  obtain ⟨C, hC, hc⟩ := h.first_test_bound
  let L (j : ℕ) := (1 + log ((2 : ℝ) ^ j)) ^ 4 * ((2 : ℝ) ^ j) ^ (2 - 2 * β)
  refine ⟨fun j => 2 * B * C * L j, (summable_second_scale_tail hb).mul_left (2 * B * C),
    fun j => by unfold L; positivity, ?_⟩
  intro N T y j hj t φ hφ δ hδ _ z
  let n := (2 : ℝ) ^ j
  have hn : 0 < n := by positivity
  have hi := hc n δ hn hδ 2 zero_le_two _ (hφ.smooth_testSlice δ z) (hφ.compact_testSlice hδ z)
    (hφ.integral_testSlice hδ z) (hφ.integral_deriv_deriv_testSlice hδ z)
  rw [spatialPair_eq hδ, abs_mul, abs_of_nonneg (sq_nonneg δ)]
  have he (x : ℝ) : frozenMode F f N T y j t x * testSlice δ z φ x =
      truncW F N T t y * modeCoeff 1 j T t * (per f (n * x) * testSlice δ z φ x) :=
    by simp only [frozenMode, noiseTerm, n, mul_assoc]
  simp_rw [he, integral_const_mul, abs_mul (truncW F N T t y * modeCoeff 1 j T t)]
  have hmin : min 1 ((δ * n) ^ 2)⁻¹ ≤ min 1 (δ * n)⁻¹ :=
    (le_total (δ*n) 1).elim
      (fun hle => le_min (min_le_left _ _) ((min_le_left _ _).trans
        ((one_le_inv₀ (mul_pos hδ hn)).mpr hle)))
      (fun hge => min_le_min le_rfl ((inv_le_inv₀ (by positivity) (mul_pos hδ hn)).mpr
        (by nlinarith)))
  have hscale := second_scale_bound hn hδ hb hb'
  calc
    _ ≤ δ ^ 2 * (B * (1 + log n) ^ 4 * (C * (2 / δ ^ 2) * min 1 (δ * n)⁻¹)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (hcoef N T t y j hj)
        (hi.trans (mul_le_mul_of_nonneg_left hmin (by positivity)))
        (abs_nonneg _) (by positivity)) (sq_nonneg _)
    _ = 2 * B * C * ((1 + log n) ^ 4 * min 1 (δ * n)⁻¹) := by field_simp
    _ ≤ 2 * B * C * (δ ^ (2 - 2 * β) * L j) :=
      mul_le_mul_of_nonneg_left hscale (by positivity)
    _ = _ := by ring

private theorem frozen_tail (h : RealBump F f c) {M : ℕ → ℝ} {S : Finset ℕ} {ε : ℝ}
    (htail : ∀ R : Finset ℕ, Disjoint R S → ‖∑ j ∈ R, M j‖ < ε)
    (T y : ℝ) {N : ℕ} (hN : S.sup id + 1 ≤ N)
    (hm : ∀ j : ℕ, 2 ≤ j → SpatialBound (frozenMode F f N T y j) (2 - 2 * β) (M j))
    (t : ℝ) {φ : ℝ → ℝ} (hφ : UnitSlice φ) {δ : ℝ} (hδ : 0 < δ) (hd : δ ≤ 1) (z : ℝ) :
    |spatialPair (frozenProduct F f N T y t) φ δ z -
      ∑ j ∈ Finset.Icc 2 (S.sup id), spatialPair (frozenMode F f (j + 1) T y j t) φ δ z| ≤
        ε * δ ^ (2 - 2 * β) := by
  let R := Finset.Icc 2 N \ Finset.Icc 2 (S.sup id)
  have hj : ∀ j ∈ R, 2 ≤ j := fun _ h => (Finset.mem_Icc.mp (Finset.mem_sdiff.mp h).1).1
  have hdis : Disjoint R S := Finset.disjoint_left.mpr fun j hr hs =>
    (Finset.mem_sdiff.mp hr).2 (Finset.mem_Icc.mpr ⟨hj j hr, Finset.le_sup (f := id) hs⟩)
  have hsub : Finset.Icc 2 (S.sup id) ⊆ Finset.Icc 2 N :=
    Finset.Icc_subset_Icc le_rfl (Nat.le_of_succ_le hN)
  have he : (∑ j ∈ Finset.Icc 2 (S.sup id), spatialPair (frozenMode F f (j + 1) T y j t) φ δ z) =
      ∑ j ∈ Finset.Icc 2 (S.sup id), spatialPair (frozenMode F f N T y j t) φ δ z :=
    Finset.sum_congr rfl fun j hmem => by
      rw [frozenMode_stable F f T y ((Nat.succ_le_succ (Finset.mem_Icc.mp hmem).2).trans hN)]
  have hc : ∀ j ∈ Finset.Icc 2 N, Continuous (frozenMode F f N T y j).uncurry :=
    fun j hj => h.continuous_frozenMode N T y (Finset.mem_Icc.mp hj).1
  rw [frozenProduct_eq_sum, pair_sum hc hφ hδ, he, ← Finset.sum_sdiff_eq_sub hsub]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
    (fun j hmem => hm j (hj j hmem) t φ hφ δ hδ hd z)).trans ?_)
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (htail R hdis).le) (by positivity)

/-- The spatial test centre may differ from the frozen angle. The cutoff
for convergence is uniform in both. -/
theorem spatial_frozen (h : RealBump F f c) (hb : 1 < β) (hb' : β < 4 / 3) :
    (∃ C : ℝ, 0 < C ∧ ∀ T y N, SpatialBound (frozenProduct F f N T y) (2 - 2 * β) C) ∧
    (∀ ε : ℝ, 0 < ε → ∃ J : ℕ, ∀ T y : ℝ, ∀ m ≥ J, ∀ n ≥ J,
      SpatialBound (frozenProduct F f n T y - frozenProduct F f m T y) (2 - 2 * β) ε) := by
  obtain ⟨M, hM, hm, hmode⟩ := spatial_frozen_modes h hb hb'
  refine ⟨⟨1 + ∑' j, M j, add_pos_of_pos_of_nonneg zero_lt_one (tsum_nonneg hm), ?_⟩, ?_⟩
  · intro T y N t φ hφ δ hδ hd z
    have hc : ∀ j ∈ Finset.Icc 2 N, Continuous (frozenMode F f N T y j).uncurry :=
      fun j hj => h.continuous_frozenMode N T y (Finset.mem_Icc.mp hj).1
    rw [frozenProduct_eq_sum, pair_sum hc hφ hδ]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
      (fun j hj => hmode N T y j (Finset.mem_Icc.mp hj).1 t φ hφ δ hδ hd z)).trans ?_)
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right ((hM.sum_le_tsum _ (fun j _ => hm j)).trans
      (le_add_of_nonneg_left zero_le_one)) (by positivity)
  intro ε hε
  obtain ⟨S, hS⟩ := summable_iff_vanishing_norm.mp hM (ε / 2) (half_pos hε)
  refine ⟨S.sup id + 1, ?_⟩
  intro T y m hm n hn t φ hφ δ hδ hd z
  rw [spatialPair_sub (h.continuous_frozenProduct n T y) (h.continuous_frozenProduct m T y) hφ hδ]
  have h₁ := frozen_tail h hS T y hn (hmode n T y) t hφ hδ hd z
  have h₂ := frozen_tail h hS T y hm (hmode m T y) t hφ hδ hd z
  rw [abs_sub_comm] at h₂
  exact (abs_sub_le _ _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

end GPAM.Six
