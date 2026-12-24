module

public import GPAM.Slices
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Parabolic tests on the spatial cover

The tests needed for the first driver and the centered product in §3 of
`counterexample.tex` are continuous with unit spatial slices and supported
in the unit time interval. This class allows all centers and positive scales.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real

namespace GPAM

/-- Only the spatial derivatives up to order two are used in these estimates.
The support rectangle contains the unit parabolic ball. -/
structure UnitTest (φ : ℝ → ℝ → ℝ) : Prop where
  continuous : Continuous φ.uncurry
  slice : ∀ t, UnitSlice (φ t)
  time_support : ∀ t, t ∉ Icc (-1) 1 → φ t = 0

/-- Parabolic dilation about the space-time point `(s, y)`. -/
def scaledTest (φ : ℝ → ℝ → ℝ) (δ s y t x : ℝ) : ℝ :=
  testSlice δ y (φ ((t - s) / δ ^ 2)) x

/-- Integrate first in the spatial cover, then in time. -/
def testPair (g φ : ℝ → ℝ → ℝ) (δ s y : ℝ) : ℝ :=
  ∫ t, ∫ x, g t x * scaledTest φ δ s y t x

/-- A bound uniform over centers, unit tests and positive scales. -/
def TestBound (g : ℝ → ℝ → ℝ) (a C : ℝ) : Prop :=
  ∀ φ : ℝ → ℝ → ℝ, UnitTest φ → ∀ δ : ℝ, 0 < δ → ∀ s y : ℝ,
    |testPair g φ δ s y| ≤ C * δ ^ a

variable {g φ : ℝ → ℝ → ℝ} {δ : ℝ}

namespace UnitTest

variable (h : UnitTest φ)
include h

theorem scaledTest_continuous (δ s y : ℝ) :
    Continuous (scaledTest φ δ s y).uncurry := by
  have hm : Continuous (fun z : ℝ × ℝ => ((z.1 - s) / δ ^ 2, (z.2 - y) / δ)) := by
    fun_prop
  exact continuous_const.mul (h.continuous.comp hm)

theorem scaledTest_space_zero (hδ : 0 < δ) {s y t x : ℝ} (hx : x ∉ Icc (y - δ) (y + δ)) :
    scaledTest φ δ s y t x = 0 := by
  unfold scaledTest testSlice
  refine mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport ?_)
  intro ht
  obtain ⟨hl, hu⟩ := (h.slice _).support ht
  rw [le_div_iff₀ hδ] at hl
  rw [div_le_iff₀ hδ] at hu
  exact hx ⟨by linarith, by linarith⟩

theorem scaledTest_time_zero (hδ : 0 < δ) {s y t x : ℝ}
    (ht : t ∉ Icc (s - δ ^ 2) (s + δ ^ 2)) :
    scaledTest φ δ s y t x = 0 := by
  have ha : (t - s) / δ ^ 2 ∉ Icc (-1) 1 := by
    rintro ⟨hl, hu⟩
    rw [le_div_iff₀ (sq_pos_of_pos hδ)] at hl
    rw [div_le_iff₀ (sq_pos_of_pos hδ)] at hu
    exact ht ⟨by linarith, by linarith⟩
  simp [scaledTest, testSlice, h.time_support _ ha]

theorem integrable_space (hg : Continuous g.uncurry) (hδ : 0 < δ) (s y t : ℝ) :
    Integrable fun x => g t x * scaledTest φ δ s y t x := by
  have hc : Continuous (fun x => g t x * scaledTest φ δ s y t x) :=
    (hg.mul (h.scaledTest_continuous δ s y)).comp (continuous_const.prodMk continuous_id)
  apply hc.integrable_of_hasCompactSupport
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := y - δ) (b := y + δ)) ?_
  intro x hx
  by_contra hn
  exact hx (mul_eq_zero_of_right _ (h.scaledTest_space_zero hδ hn))

theorem integrable_time (hg : Continuous g.uncurry) (hδ : 0 < δ) (s y : ℝ) :
    Integrable fun t => ∫ x, g t x * scaledTest φ δ s y t x := by
  have hc : Continuous (fun t => ∫ x, g t x * scaledTest φ δ s y t x) := by
    apply continuousOn_univ.mp
    refine continuousOn_integral_of_compact_support
      (isCompact_Icc (a := y - δ) (b := y + δ))
      (hg.mul (h.scaledTest_continuous δ s y)).continuousOn ?_
    exact fun _ _ _ hx => mul_eq_zero_of_right _ (h.scaledTest_space_zero hδ hx)
  apply hc.integrable_of_hasCompactSupport
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := s - δ ^ 2) (b := s + δ ^ 2)) ?_
  intro t ht
  by_contra hn
  exact ht (by simp [h.scaledTest_time_zero hδ hn])

end UnitTest

/-- Removing the time support factor costs exactly the length `2δ²`. -/
theorem testBound_of_slice {a C : ℝ}
    (h : ∀ ψ : ℝ → ℝ, UnitSlice ψ → ∀ δ : ℝ, 0 < δ → ∀ y t : ℝ,
      |∫ x, g t x * testSlice δ y ψ x| ≤ C * (δ ^ 2)⁻¹ * δ ^ a) :
    TestBound g a (2 * C) := by
  intro φ hφ δ hδ s y
  let I := Icc (s - δ ^ 2) (s + δ ^ 2)
  let G (t : ℝ) := ∫ x, g t x * scaledTest φ δ s y t x
  have hz : ∀ t, t ∉ I → G t = 0 := by
    intro t ht
    simp [G, hφ.scaledTest_time_zero hδ ht]
  have hb : ∀ t ∈ I, ‖G t‖ ≤ C * (δ ^ 2)⁻¹ * δ ^ a := by
    intro t _
    rw [Real.norm_eq_abs]
    exact h _ (hφ.slice _) δ hδ y t
  change |∫ t, G t| ≤ _
  rw [← Real.norm_eq_abs, ← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  refine (norm_setIntegral_le_of_norm_le_const isCompact_Icc.measure_lt_top hb).trans_eq ?_
  rw [Real.volume_real_Icc_of_le (by linarith [sq_nonneg δ] : s - δ ^ 2 ≤ s + δ ^ 2)]
  field_simp
  ring

theorem testPair_sum {u : ℕ → ℝ → ℝ → ℝ} {S : Finset ℕ}
    (hu : ∀ j ∈ S, Continuous (u j).uncurry)
    (hφ : UnitTest φ) (hδ : 0 < δ) (s y : ℝ) :
    testPair (fun t x => ∑ j ∈ S, u j t x) φ δ s y =
      ∑ j ∈ S, testPair (u j) φ δ s y := by
  unfold testPair
  simp_rw [Finset.sum_mul]
  have hi (t : ℝ) := integral_finsetSum S (fun j hj => hφ.integrable_space (hu j hj) hδ s y t)
  simp_rw [hi]
  exact integral_finsetSum S (fun j hj => hφ.integrable_time (hu j hj) hδ s y)

namespace TestBound

variable {a C D : ℝ}

theorem mono (h : TestBound g a C) (hCD : C ≤ D) : TestBound g a D :=
  fun φ hφ δ hδ s y => (h φ hφ δ hδ s y).trans
    (mul_le_mul_of_nonneg_right hCD (rpow_nonneg hδ.le _))

theorem neg (h : TestBound g a C) : TestBound (-g) a C := by
  intro φ hφ δ hδ s y
  simpa only [testPair, Pi.neg_apply, neg_mul, integral_neg, abs_neg] using h φ hφ δ hδ s y

theorem sum {u : ℕ → ℝ → ℝ → ℝ} {S : Finset ℕ} {M : ℕ → ℝ}
    (hu : ∀ j ∈ S, Continuous (u j).uncurry)
    (hb : ∀ j ∈ S, TestBound (u j) a (M j)) :
    TestBound (fun t x => ∑ j ∈ S, u j t x) a (∑ j ∈ S, M j) := by
  intro φ hφ δ hδ s y
  rw [testPair_sum hu hφ hδ, Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun j hj => hb j hj φ hφ δ hδ s y)

end TestBound
end GPAM
