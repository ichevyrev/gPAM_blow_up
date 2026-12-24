module

public import GPAM.Centered

/-!
# Testing smooth fields vanishing on the diagonal

A first derivative bound in a box of radius one about each base point
gives order one under centered parabolic testing.
-/

public section
noncomputable section

open MeasureTheory Real Set

namespace GPAM.Reconstruction

variable {G : ℝ → ℝ → ℝ → ℝ → ℝ} {M : ℝ}

private theorem integral_box {u : ℝ → ℝ} {a r B : ℝ} (hr : 0 ≤ r)
    (hz : ∀ x, x ∉ Icc (a - r) (a + r) → u x = 0)
    (hb : ∀ x ∈ Icc (a - r) (a + r), |u x| ≤ B) :
    |∫ x, u x| ≤ 2 * r * B := by
  rw [← Real.norm_eq_abs, ← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  have hn : ∀ x ∈ Icc (a - r) (a + r), ‖u x‖ ≤ B := hb
  refine (norm_setIntegral_le_of_norm_le_const isCompact_Icc.measure_lt_top hn).trans_eq ?_
  rw [Real.volume_real_Icc_of_le (by linarith : a - r ≤ a + r)]
  ring

/-- A Lipschitz bound relative to the diagonal gives a gain of one test scale. -/
theorem diagonal_bound (hM : 0 ≤ M) (hc : ∀ s y, Continuous (G s y).uncurry)
    (hz : ∀ s y, G s y s y = 0)
    (hl : ∀ s y t x, |t - s| ≤ 1 → |x - y| ≤ 1 →
      |G s y t x - G s y s y| ≤ M * (|t - s| + |x - y|)) :
    CenteredBound G 1 (8 * M) := by
  refine ⟨hc, fun φ hφ δ hδ hd s y => ?_⟩
  let B := 2 * M * δ * (δ ^ 3)⁻¹
  have hsq : δ ^ 2 ≤ δ := by nlinarith
  have he : 8 * M * δ ^ (1 : ℝ) = 2 * δ ^ 2 * (2 * δ * B) := by
    rw [Real.rpow_one]
    unfold B
    field_simp
    ring
  rw [he, testPair]
  apply integral_box (a := s) (sq_nonneg δ)
  · intro t ht
    simp [hφ.scaledTest_time_zero hδ ht]
  intro t ht
  have hts : |t - s| ≤ δ :=
    (abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩ : |t - s| ≤ δ ^ 2).trans hsq
  apply integral_box (a := y) hδ.le
  · intro x hx
    rw [hφ.scaledTest_space_zero hδ hx, mul_zero]
  intro x hx
  have hxy : |x - y| ≤ δ := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hG := hl s y t x (hts.trans hd) (hxy.trans hd)
  rw [hz, sub_zero] at hG
  have hg : |G s y t x| ≤ 2 * M * δ :=
    hG.trans ((mul_le_mul_of_nonneg_left (add_le_add hts hxy) hM).trans_eq (by ring))
  have hψ : |scaledTest φ δ s y t x| ≤ (δ ^ 3)⁻¹ := by
    rw [scaledTest, testSlice, abs_mul, abs_of_pos (by positivity : 0 < (δ ^ 3)⁻¹)]
    exact mul_le_of_le_one_right (by positivity) ((hφ.slice _).bound _)
  rw [abs_mul]
  exact mul_le_mul hg hψ (abs_nonneg _) (by positivity)

/-- A bound on the derivative of the uncurried field gives the same estimate. -/
theorem diagonal_bound_of_fderiv (hM : 0 ≤ M) (hc : ∀ s y, Continuous (G s y).uncurry)
    (hz : ∀ s y, G s y s y = 0)
    (hd : ∀ s y t x, |t - s| ≤ 1 → |x - y| ≤ 1 →
      DifferentiableAt ℝ (G s y).uncurry (t,x) ∧ ‖fderiv ℝ (G s y).uncurry (t,x)‖ ≤ M) :
    CenteredBound G 1 (8 * M) := by
  apply diagonal_bound hM hc hz
  intro s y t x hts hxy
  have hm (p : ℝ × ℝ) : p ∈ Metric.closedBall (s,y) 1 ↔
      |p.1 - s| ≤ 1 ∧ |p.2 - y| ≤ 1 := by
    rw [Metric.mem_closedBall, dist_eq_norm, norm_prod_le_iff]
    rfl
  have he (p : ℝ × ℝ) (hp : p ∈ Metric.closedBall (s,y) 1) :=
    hd s y p.1 p.2 ((hm p).mp hp).1 ((hm p).mp hp).2
  have hb := (convex_closedBall (s,y) 1).norm_image_sub_le_of_norm_fderiv_le
    (f := (G s y).uncurry) (fun p hp => (he p hp).1) (fun p hp => (he p hp).2)
    (Metric.mem_closedBall_self zero_le_one) ((hm (t,x)).mpr ⟨hts,hxy⟩)
  exact hb.trans (mul_le_mul_of_nonneg_left (norm_prod_le_iff.mpr
    ⟨le_add_of_nonneg_right (abs_nonneg _), le_add_of_nonneg_left (abs_nonneg _)⟩) hM)

end GPAM.Reconstruction
