module

public import GPAM.Multiplier

/-!
# Child tests for parabolic subdivision

A test pulled back to a box at a finer scale is multiplied by one tile in
each coordinate. The coefficient `1/4` absorbs the terms in the spatial
Leibniz formula, so each child is again a unit test.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace GPAM.Reconstruction

variable {φ : ℝ → ℝ → ℝ} {w : ℝ → ℝ} {L δ : ℝ}

/-- The child centered at `(a,b)` in the coordinates of the parent. -/
def child (φ : ℝ → ℝ → ℝ) (w : ℝ → ℝ) (L a b t x : ℝ) : ℝ :=
  (w t / 4 * φ (a + t / L ^ 2) (b + x / L)) * w x

private theorem deriv_childFactor (f : ℝ → ℝ) (c b L : ℝ) :
    deriv (fun x ↦ c * f (b + x / L)) =
      fun x ↦ c * (L⁻¹ * deriv f (b + x / L)) := by
  funext x
  simp only [div_eq_inv_mul]
  rw [deriv_const_mul_field, deriv_comp_mul_left L⁻¹ (fun z ↦ f (b + z)),
    deriv_comp_const_add, smul_eq_mul]

private theorem child_slice {f : ℝ → ℝ} (hf : UnitSlice f) (hw : UnitSlice w)
    (hL : 1 ≤ L) (t b : ℝ) :
    UnitSlice (fun x ↦ (w t / 4 * f (b + x / L)) * w x) := by
  have hc : ContDiff ℝ 2 (fun x ↦ w t / 4 * f (b + x / L)) :=
    contDiff_const.mul (hf.smooth.comp (contDiff_const.add (contDiff_id.div_const _)))
  have ht : |w t / 4| ≤ 1 / 4 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    exact div_le_div_of_nonneg_right (hw.bound t) (by norm_num)
  have he {a b c : ℝ} (ha : |a| ≤ c) (hb : |b| ≤ 1) : |a * b| ≤ c := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hb).trans ha
  have hd : |L⁻¹| ≤ 1 := by
    rw [abs_of_pos (inv_pos.mpr (zero_lt_one.trans_le hL))]
    exact inv_le_one_of_one_le₀ hL
  refine hw.mul_quarter hc ?_ ?_ ?_
  · exact fun x _ ↦ he ht (hf.bound _)
  · intro x _
    rw [deriv_childFactor]
    exact he ht (he hd (hf.bound_deriv _))
  · intro x _
    rw [deriv_childFactor]
    simp_rw [← mul_assoc]
    rw [deriv_childFactor]
    exact he (he ht hd) (he hd (hf.bound_deriv_deriv _))

theorem unit_child (hφ : UnitTest φ) (hw : UnitSlice w)
    (hL : 1 ≤ L) (a b : ℝ) : UnitTest (child φ w L a b) := by
  refine ⟨?_, fun t ↦ child_slice (hφ.slice _) hw hL t b, ?_⟩
  · have hc : Continuous (fun p : ℝ × ℝ ↦ (a + p.1 / L ^ 2, b + p.2 / L)) := by fun_prop
    exact (((hw.smooth.continuous.comp continuous_fst).div_const _).mul
      (hφ.continuous.comp hc)).mul (hw.smooth.continuous.comp continuous_snd)
  · intro t ht
    have he := image_eq_zero_of_notMem_tsupport (fun h ↦ ht (hw.support h))
    funext x
    simp [child, he]

/-- At scale `δ/L`, the scaled child is a tile times the scaled parent.
The factor `L³` accounts for the parabolic volume. -/
theorem scaled_child (φ : ℝ → ℝ → ℝ) (w : ℝ → ℝ) (hL : 0 < L)
    (hδ : 0 < δ) (s y a b t x : ℝ) :
    scaledTest (child φ w L a b) (δ / L) (s + δ ^ 2 * a) (y + δ * b) t x =
      (L ^ 3 / 4 * scaledTest φ δ s y t x) *
        (w (L ^ 2 * ((t - s) / δ ^ 2 - a)) * w (L * ((x - y) / δ - b))) := by
  have ht : (t - (s + δ ^ 2 * a)) / (δ / L) ^ 2 =
      L ^ 2 * ((t - s) / δ ^ 2 - a) := by field_simp; ring
  have hx : (x - (y + δ * b)) / (δ / L) =
      L * ((x - y) / δ - b) := by field_simp; ring
  rw [scaledTest, testSlice, child, scaledTest, testSlice, ht, hx,
    mul_div_cancel_left₀ _ (sq_pos_of_pos hL).ne', mul_div_cancel_left₀ _ hL.ne',
    add_sub_cancel, add_sub_cancel]
  field_simp

/-- A pointwise subdivision gives the same subdivision of every pairing with
a continuous field. -/
theorem testPair_of_split {m : ℕ} {u v : ℕ → ℝ} {ψ : ℕ → ℝ → ℝ → ℝ}
    {s y r A : ℝ} (hr : 0 < r)
    (hψ : ∀ i ∈ Finset.range m, UnitTest (ψ i))
    (he : ∀ t x, scaledTest φ δ s y t x =
      A * ∑ i ∈ Finset.range m, scaledTest (ψ i) r (u i) (v i) t x)
    (g : ℝ → ℝ → ℝ) (hg : Continuous g.uncurry) :
    testPair g φ δ s y =
      A * ∑ i ∈ Finset.range m, testPair g (ψ i) r (u i) (v i) := by
  have hm (t x : ℝ) : g t x * scaledTest φ δ s y t x =
      A * ∑ i ∈ Finset.range m, g t x * scaledTest (ψ i) r (u i) (v i) t x := by
    rw [he, ← Finset.mul_sum, mul_left_comm]
  have hi (t : ℝ) := integral_finsetSum (Finset.range m)
    (fun i hi ↦ (hψ i hi).integrable_space hg hr (u i) (v i) t)
  unfold testPair
  simp_rw [hm, integral_const_mul, hi]
  rw [integral_finsetSum _ (fun i hi ↦ (hψ i hi).integrable_time hg hr (u i) (v i))]

end GPAM.Reconstruction
