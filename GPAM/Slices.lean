module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Support
public import Mathlib.Analysis.Calculus.Deriv.CompMul
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Spatial slices of the parabolic tests

Only the spatial derivatives up to order two are needed from a unit test
at fixed time. The parabolic normalization has exponent three, so the spatial
L¹ bounds have exponents two through four.
-/

public section

open MeasureTheory Set

namespace GPAM

/-- Conditions on one spatial slice of a unit test from §3. -/
structure UnitSlice (φ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ 2 φ
  support : tsupport φ ⊆ Icc (-1) 1
  bound : ∀ x, |φ x| ≤ 1
  bound_deriv : ∀ x, |deriv φ x| ≤ 1
  bound_deriv_deriv : ∀ x, |deriv (deriv φ) x| ≤ 1

/-- A spatial slice of the parabolically rescaled test, centered at `y`. -/
@[expose] noncomputable def testSlice (δ y : ℝ) (φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  (δ ^ 3)⁻¹ * φ ((x - y) / δ)

variable {φ : ℝ → ℝ} {δ : ℝ}

private theorem rescaled_mem (hs : tsupport φ ⊆ Icc (-1) 1) (hδ : 0 < δ)
    {x y : ℝ} (hx : φ ((x - y) / δ) ≠ 0) : x ∈ Icc (y - δ) (y + δ) := by
  obtain ⟨hl, hu⟩ := hs (subset_tsupport φ hx)
  rw [le_div_iff₀ hδ] at hl
  rw [div_le_iff₀ hδ] at hu
  constructor <;> linarith

private theorem integral_rescaled_abs (hs : tsupport φ ⊆ Icc (-1) 1) (hb : ∀ x, |φ x| ≤ 1)
    (hδ : 0 < δ) (y : ℝ) (k : ℕ) :
    (∫ x, |(δ ^ (k + 1))⁻¹ * φ ((x - y) / δ)|) ≤ 2 / δ ^ k := by
  let g (x : ℝ) := |(δ ^ (k + 1))⁻¹ * φ ((x - y) / δ)|
  have hg : ∀ x, x ∉ Icc (y - δ) (y + δ) → g x = 0 := by
    intro x hx
    have hz : φ ((x - y) / δ) = 0 := by_contra fun h => hx (rescaled_mem hs hδ h)
    simp [g, hz]
  have hnorm : ∀ x ∈ Icc (y - δ) (y + δ), ‖g x‖ ≤ (δ ^ (k + 1))⁻¹ := by
    intro x _
    unfold g
    rw [Real.norm_eq_abs, abs_abs, abs_mul, abs_of_pos (by positivity : 0 < (δ ^ (k + 1))⁻¹)]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (hb ((x - y) / δ))      (by positivity : 0 ≤ (δ ^ (k + 1))⁻¹)
  change (∫ x, g x) ≤ _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hg]
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const isCompact_Icc.measure_lt_top hnorm).trans_eq ?_
  rw [Real.volume_real_Icc_of_le (by linarith : y - δ ≤ y + δ), pow_succ]
  field_simp
  ring

private theorem deriv_rescaled (φ : ℝ → ℝ) (δ y : ℝ) (k : ℕ) :
    deriv (fun x => (δ ^ k)⁻¹ * φ ((x - y) / δ)) =
      fun x => (δ ^ (k + 1))⁻¹ * deriv φ ((x - y) / δ) := by
  funext x
  rw [deriv_const_mul_field]
  simp only [div_eq_inv_mul]
  rw [deriv_comp_sub_const (fun z => φ (δ⁻¹ * z)), deriv_comp_mul_left, smul_eq_mul,
    pow_succ, mul_inv, mul_assoc]

namespace UnitSlice

variable (h : UnitSlice φ)
include h

theorem smooth_testSlice (δ y : ℝ) : ContDiff ℝ 2 (testSlice δ y φ) := by
  unfold testSlice
  have hc := h.smooth
  fun_prop

theorem compact_testSlice (hδ : 0 < δ) (y : ℝ) : HasCompactSupport (testSlice δ y φ) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := y - δ) (b := y + δ)) ?_
  intro x hx
  exact rescaled_mem h.support hδ (mul_ne_zero_iff.mp hx).2

theorem integral_testSlice (hδ : 0 < δ) (y : ℝ) :
    (∫ x, |testSlice δ y φ x|) ≤ 2 / δ ^ 2 :=
  integral_rescaled_abs h.support h.bound hδ y 2

theorem integral_deriv_testSlice (hδ : 0 < δ) (y : ℝ) :
    (∫ x, |deriv (testSlice δ y φ) x|) ≤ 2 / δ ^ 3 := by
  unfold testSlice
  rw [deriv_rescaled]
  exact integral_rescaled_abs (tsupport_deriv_subset.trans h.support) h.bound_deriv hδ y 3

theorem integral_deriv_deriv_testSlice (hδ : 0 < δ) (y : ℝ) :
    (∫ x, |deriv (deriv (testSlice δ y φ)) x|) ≤ 2 / δ ^ 4 := by
  unfold testSlice
  rw [deriv_rescaled, deriv_rescaled]
  exact integral_rescaled_abs (tsupport_deriv_subset.trans (tsupport_deriv_subset.trans h.support))
    h.bound_deriv_deriv hδ y 4

end UnitSlice
end GPAM
