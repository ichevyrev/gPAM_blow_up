module

public import GPAM.Powers

/-!
# Polynomial decorations of convergent columns

Multiplication on the distribution space is the transpose of multiplication
on smooth compactly supported tests. In the centered testing estimates a time
increment gains two orders and a spatial increment gains one order. Iterating
these operations gives the expected parabolic grading for every monomial.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Filter
open scoped Topology ContDiff Distributions

namespace GPAM.Reconstruction

variable {G : ℕ → Germ} {a b : ℝ}

/-- The product with a smooth field, continuous for the compact convergence
topology on distributions. -/
def smoothMultiply {w : ℝ → ℝ → ℝ} (hw : ContDiff ℝ ∞ w.uncurry) :
    PlaneDistribution →L[ℝ] PlaneDistribution :=
  (TestFunction.bilinLeftCLM (ContinuousLinearMap.mul ℝ ℝ) hw).precompCompactConvergenceCLM ℝ

theorem smoothMultiply_apply {w : ℝ → ℝ → ℝ} (hw : ContDiff ℝ ∞ w.uncurry)
    (U : PlaneDistribution) (φ : PlaneTest) :
    smoothMultiply hw U φ = U (TestFunction.bilinLeftCLM (ContinuousLinearMap.mul ℝ ℝ) hw φ) :=
  rfl

theorem smoothMultiply_induced {w g : ℝ → ℝ → ℝ} (hw : ContDiff ℝ ∞ w.uncurry)
    (hg : Continuous g.uncurry) :
    smoothMultiply hw (inducedDistribution g) = inducedDistribution (w * g) := by
  have hc : Continuous (w * g).uncurry := hw.continuous.mul hg
  ext φ
  rw [smoothMultiply_apply, inducedDistribution_apply hg, inducedDistribution_apply hc]
  congr 1
  funext t
  congr 1
  funext x
  change g t x * (φ (t, x) * w t x) = w t x * g t x * φ (t, x)
  ring

theorem ColumnConverges.smoothMultiply_tendsto (h : ColumnConverges G a)
    (s y : ℝ) {w : ℝ → ℝ → ℝ} (hw : ContDiff ℝ ∞ w.uncurry) :
    Tendsto (fun n ↦ inducedDistribution (w * G n s y)) atTop
      (𝓝 (smoothMultiply hw (columnLimit G s y))) := by
  obtain ⟨_, _, hc⟩ := h.bounded
  exact (((smoothMultiply hw).continuous.tendsto _).comp (h.distributions s y)).congr
    fun n ↦ smoothMultiply_induced hw ((hc n).continuous s y)

/-- The time coordinate pulled back to a parabolically rescaled test. -/
def timeWeightedTest (φ : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ := t / 8 * φ t x

theorem unit_timeWeightedTest {φ : ℝ → ℝ → ℝ} (h : UnitTest φ) :
    UnitTest (timeWeightedTest φ) := by
  have ht : DerivativeBound (fun t _ ↦ t) 1 :=
    ⟨continuous_fst, fun _ ↦ differentiable_id, fun _ ↦ contDiff_const,
      by simp, by simp, by simp⟩
  unfold timeWeightedTest
  simpa only [scaledIncrement, zero_add, one_mul, sub_zero, mul_one, one_pow]
    using ht.scaled_unitTest zero_lt_one zero_lt_one le_rfl 0 0 h

theorem time_coordinate_pair (g φ : ℝ → ℝ → ℝ) {δ : ℝ} (hδ : 0 < δ) (s y : ℝ) :
    testPair (fun t x ↦ (t - s) * g t x) φ δ s y =
      8 * δ ^ 2 * testPair g (timeWeightedTest φ) δ s y := by
  rw [testPair, testPair, ← integral_const_mul]
  congr 1
  funext t
  rw [← integral_const_mul]
  congr 1
  funext x
  unfold scaledTest testSlice timeWeightedTest
  field_simp

private theorem multiply_column {w : Germ} (h : ColumnConverges G a)
    (hw : ∀ s y, ContDiff ℝ ∞ (w s y).uncurry)
    (hp : ∀ φ : ℝ → ℝ → ℝ, UnitTest φ → ∃ ψ : ℝ → ℝ → ℝ, UnitTest ψ ∧
      ∀ δ : ℝ, 0 < δ → ∀ s y : ℝ, ∀ g : ℝ → ℝ → ℝ,
        testPair (w s y * g) φ δ s y = 8 * δ ^ b * testPair g ψ δ s y) :
    ColumnConverges (fun n ↦ w * G n) (b + a) := by
  have hb {U : Germ} {C : ℝ} (hu : CenteredBound U a C) :
      CenteredBound (w * U) (b + a) (8 * C) := by
    refine ⟨fun s y ↦ (hw s y).continuous.mul (hu.continuous s y), ?_⟩
    intro φ hφ δ hδ hd s y
    obtain ⟨ψ, hψ, he⟩ := hp φ hφ
    rw [Pi.mul_apply, Pi.mul_apply, he δ hδ, abs_mul,
      abs_of_pos (show 0 < 8 * δ ^ b by positivity), rpow_add hδ]
    exact (mul_le_mul_of_nonneg_left (hu.bound ψ hψ δ hδ hd s y) (by positivity)).trans_eq
      (by ring)
  obtain ⟨C, hC, hc⟩ := h.bounded
  refine ⟨⟨8 * C, by positivity, fun n ↦ hb (hc n)⟩, ?_, ?_⟩
  · intro ε hε
    obtain ⟨J, hj⟩ := h.cauchy (ε / 8) (by positivity)
    refine ⟨J, fun m hm n hn ↦ ?_⟩
    rw [← mul_sub]
    exact (hb (hj m hm n hn)).mono (by linarith)
  · intro s y
    apply tendsto_nhds_limUnder
    exact ⟨_, h.smoothMultiply_tendsto s y (hw s y)⟩

theorem ColumnConverges.space (h : ColumnConverges G a) :
    ColumnConverges (fun n s y t x ↦ (x - y) * G n s y t x) (1 + a) := by
  refine multiply_column (w := fun _ y _ x ↦ x - y) h
    (fun _ _ ↦ contDiff_snd.sub contDiff_const) ?_
  intro φ hφ
  refine ⟨weightedTest φ, hφ.weighted, fun δ hδ s y g ↦ ?_⟩
  rw [rpow_one]
  exact coordinate_pair g φ hδ s y

theorem ColumnConverges.time (h : ColumnConverges G a) :
    ColumnConverges (fun n s y t x ↦ (t - s) * G n s y t x) (2 + a) := by
  refine multiply_column (w := fun s _ t _ ↦ t - s) h
    (fun _ _ ↦ contDiff_fst.sub contDiff_const) ?_
  intro φ hφ
  refine ⟨timeWeightedTest φ, unit_timeWeightedTest hφ, fun δ hδ s y g ↦ ?_⟩
  rw [rpow_two]
  exact time_coordinate_pair g φ hδ s y

/-- All space-time monomials preserve convergence with their full parabolic degree. -/
theorem ColumnConverges.polynomial (h : ColumnConverges G a) (r l : ℕ) :
    ColumnConverges (fun n s y t x ↦ (t - s) ^ r * (x - y) ^ l * G n s y t x)
      (2 * (r : ℝ) + l + a) := by
  induction r with
  | zero =>
    induction l with
    | zero => simpa using h
    | succ l ih =>
      convert ih.space using 1
      · funext n s y t x
        rw [pow_succ]
        ring
      · push_cast
        ring
  | succ r ih =>
    convert ih.time using 1
    · funext n s y t x
      rw [pow_succ]
      ring
    · push_cast
      ring

/-- The limit distribution is the corresponding monomial times the original
limit, with coordinates taken about the same base point. -/
theorem ColumnConverges.polynomial_limit (h : ColumnConverges G a) (r l : ℕ) (s y : ℝ) :
    columnLimit (fun n s y t x ↦ (t - s) ^ r * (x - y) ^ l * G n s y t x) s y =
      smoothMultiply (w := fun t x ↦ (t - s) ^ r * (x - y) ^ l)
        (by unfold Function.uncurry; fun_prop) (columnLimit G s y) :=
  tendsto_nhds_unique ((h.polynomial r l).distributions s y)
    (h.smoothMultiply_tendsto s y (w := fun t x ↦ (t - s) ^ r * (x - y) ^ l)
      (by unfold Function.uncurry; fun_prop))

end GPAM.Reconstruction
