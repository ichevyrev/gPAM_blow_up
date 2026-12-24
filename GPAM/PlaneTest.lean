module

public import GPAM.Spacetime
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Compactly supported smooth tests and parabolic scaling

Every nonzero test on the plane can be expressed as a multiple of a rescaled
unit test. On a fixed compact support the multiple is controlled by one
continuous seminorm involving just the first two spatial derivatives.
-/

@[expose] public section

noncomputable section

open MeasureTheory TopologicalSpace Set
open scoped Distributions BoundedContinuousFunction ContDiff

namespace GPAM

abbrev PlaneTest := 𝓓((⊤ : Opens (ℝ × ℝ)), ℝ)

abbrev PlaneDistribution := 𝓓'((⊤ : Opens (ℝ × ℝ)), ℝ)

/-- The regular distribution associated to a field on the space-time cover. -/
def inducedDistribution (u : ℝ → ℝ → ℝ) : PlaneDistribution :=
  Distribution.ofFun ⊤ u.uncurry volume ⊤

theorem inducedDistribution_apply {u : ℝ → ℝ → ℝ} (hu : Continuous u.uncurry)
    (φ : PlaneTest) : inducedDistribution u φ = ∫ t, ∫ x, u t x * φ (t, x) := by
  rw [inducedDistribution, Distribution.ofFun_apply (hu.locallyIntegrable.locallyIntegrableOn _)]
  have hi : Integrable (fun p : ℝ × ℝ ↦ φ p • u.uncurry p) (volume.prod volume) :=
    (φ.continuous.smul hu).integrable_of_hasCompactSupport φ.hasCompactSupport.smul_right
  rw [Measure.volume_eq_prod, integral_prod _ hi]
  simp only [smul_eq_mul, Function.uncurry_apply_pair, mul_comm]

namespace PlaneTest

/-- Differentiation along the spatial coordinate. -/
def dx : PlaneTest →L[ℝ] PlaneTest := TestFunction.lineDerivCLM ℝ (0, 1)

def supCLM : PlaneTest →L[ℝ] (ℝ × ℝ) →ᵇ ℝ :=
  TestFunction.toBoundedContinuousFunctionCLM ℝ

/-- The spatial test seminorm including orders zero, one and two. -/
def size (φ : PlaneTest) : ℝ :=
  max ‖supCLM φ‖ (max ‖supCLM (dx φ)‖ ‖supCLM (dx (dx φ))‖)

theorem continuous_size : Continuous size :=
  supCLM.continuous.norm.max (((supCLM.comp dx).continuous.norm).max
    ((supCLM.comp (dx.comp dx)).continuous.norm))

@[simp] theorem size_zero : size 0 = 0 := by simp [size]

theorem size_nonneg (φ : PlaneTest) : 0 ≤ size φ := (norm_nonneg _).trans (le_max_left ..)

theorem le_size (φ : PlaneTest) (p : ℝ × ℝ) : |φ p| ≤ size φ :=
  ((supCLM φ).norm_coe_le_norm p).trans (le_max_left ..)

theorem dx_le_size (φ : PlaneTest) (p : ℝ × ℝ) : |dx φ p| ≤ size φ :=
  ((supCLM (dx φ)).norm_coe_le_norm p).trans ((le_max_left ..).trans (le_max_right ..))

theorem dx_dx_le_size (φ : PlaneTest) (p : ℝ × ℝ) : |dx (dx φ) p| ≤ size φ :=
  ((supCLM (dx (dx φ))).norm_coe_le_norm p).trans ((le_max_right ..).trans (le_max_right ..))

theorem size_pos {φ : PlaneTest} (hφ : φ ≠ 0) : 0 < size φ := by
  by_contra! h
  exact hφ (TestFunction.ext fun p ↦ abs_nonpos_iff.mp ((le_size φ p).trans h))

private theorem deriv_dilate (φ : PlaneTest) (a t δ : ℝ) :
    deriv (fun x ↦ a * φ (t, δ * x)) = fun x ↦ a * (δ * dx φ (t, δ * x)) := by
  funext x
  have hd : HasDerivAt (fun y : ℝ ↦ (t, δ * y)) (δ • ((0, 1) : ℝ × ℝ)) x := by
    rw [Prod.smul_mk, smul_zero, smul_eq_mul, mul_one]
    exact (hasDerivAt_const _ _).prodMk (hasDerivAt_const_mul δ)
  have he := ((φ.contDiff.differentiable (by simp) (t, δ * x)).hasFDerivAt.comp_hasDerivAt
    x hd).const_mul a
  rw [dx, TestFunction.lineDerivCLM_eq_fderivCLM,
    TestFunction.fderivCLM_apply_of_le _ (by simp)]
  simpa only [Function.comp_def, map_smul, smul_eq_mul] using he.deriv

/-- Normalize a test supported in the ball of radius `δ ≥ 1`. -/
def normalized (φ : PlaneTest) (δ t x : ℝ) : ℝ :=
  (δ ^ 2 * size φ)⁻¹ * φ (δ ^ 2 * t, δ * x)

theorem unit_normalized {φ : PlaneTest} (hφ : φ ≠ 0) {δ : ℝ} (hδ : 1 ≤ δ)
    (hs : ∀ p ∈ tsupport φ, ‖p‖ ≤ δ) : UnitTest (normalized φ δ) := by
  have hδ₀ := zero_lt_one.trans_le hδ
  have hφ₀ := size_pos hφ
  have hsq : δ ≤ δ ^ 2 := le_self_pow₀ hδ (by decide)
  have hsp {t x : ℝ} (hx : normalized φ δ t x ≠ 0) :
      t ∈ Icc (-1 : ℝ) 1 ∧ x ∈ Icc (-1 : ℝ) 1 := by
    have hu := hs (δ ^ 2 * t, δ * x) (subset_tsupport _ (mul_ne_zero_iff.mp hx).2)
    rw [norm_prod_le_iff] at hu
    have h₁ : |δ ^ 2 * t| ≤ δ := hu.1
    have h₂ : |δ * x| ≤ δ := hu.2
    rw [abs_mul, abs_of_pos (sq_pos_of_pos hδ₀)] at h₁
    rw [abs_mul, abs_of_pos hδ₀] at h₂
    exact ⟨abs_le.mp ((mul_le_mul_iff_right₀ (sq_pos_of_pos hδ₀)).mp
      (by rw [mul_one]; exact h₁.trans hsq)), abs_le.mp
      ((mul_le_mul_iff_right₀ hδ₀).mp (by rwa [mul_one]))⟩
  have hbound {a : ℝ} (ha : |a| ≤ δ ^ 2 * size φ) :
      |(δ ^ 2 * size φ)⁻¹ * a| ≤ 1 := by
    rw [abs_mul, abs_of_pos (by positivity), inv_mul_le_iff₀ (by positivity), mul_one]
    exact ha
  have hc : ContDiff ℝ ∞ φ := φ.contDiff
  constructor
  · unfold Function.uncurry normalized
    fun_prop
  · intro t
    constructor
    · have h₂ := contDiff_infty.mp hc 2
      unfold normalized
      fun_prop
    · exact closure_minimal (fun _ hx ↦ (hsp hx).2) isClosed_Icc
    · intro x
      exact hbound ((le_size φ _).trans (le_mul_of_one_le_left hφ₀.le (one_le_pow₀ hδ)))
    · intro x
      unfold normalized
      rw [deriv_dilate]
      apply hbound
      rw [abs_mul, abs_of_pos hδ₀]
      exact mul_le_mul hsq (dx_le_size φ _) (abs_nonneg _) (sq_nonneg _)
    · intro x
      unfold normalized
      rw [deriv_dilate]
      simp_rw [← mul_assoc]
      rw [deriv_dilate]
      dsimp only
      rw [mul_assoc]
      apply hbound
      rw [← mul_assoc, ← sq, abs_mul, abs_of_pos (sq_pos_of_pos hδ₀)]
      exact mul_le_mul_of_nonneg_left (dx_dx_le_size φ _) (sq_nonneg _)
  · intro t ht
    funext x
    exact by_contra fun h ↦ ht (hsp (x := x) (t := t) h).1

theorem exists_radius (φ : PlaneTest) : ∃ δ : ℝ, 1 ≤ δ ∧ ∀ p ∈ tsupport φ, ‖p‖ ≤ δ := by
  obtain ⟨C, hC⟩ := (show IsCompact (tsupport φ) from φ.hasCompactSupport).isBounded.exists_norm_le
  exact ⟨max 1 C, le_max_left .., fun p hp ↦ (hC p hp).trans (le_max_right ..)⟩

theorem induced_normalized {u : ℝ → ℝ → ℝ} (hu : Continuous u.uncurry)
    {φ : PlaneTest} (hφ : φ ≠ 0) {δ : ℝ} (hδ : 1 ≤ δ) :
    inducedDistribution u φ = δ ^ 5 * size φ * testPair u (normalized φ δ) δ 0 0 := by
  have hδ₀ := zero_lt_one.trans_le hδ
  have hφ₀ := size_pos hφ
  rw [inducedDistribution_apply hu, testPair, ← integral_const_mul]
  congr 1
  funext t
  rw [← integral_const_mul]
  congr 1
  funext x
  rw [scaledTest, testSlice, normalized, sub_zero, sub_zero,
    mul_div_cancel₀ _ (sq_pos_of_pos hδ₀).ne', mul_div_cancel₀ _ hδ₀.ne']
  field_simp

/-- On each fixed compact support the parabolic bound is a bound by the
continuous seminorm `size`, with the same constant for every test there. -/
theorem induced_bound {u : ℝ → ℝ → ℝ} (hu : Continuous u.uncurry)
    {a C : ℝ} (hb : TestBound u a C) {δ : ℝ} (hδ : 1 ≤ δ)
    (φ : PlaneTest) (hs : ∀ p ∈ tsupport φ, ‖p‖ ≤ δ) :
    ‖inducedDistribution u φ‖ ≤ δ ^ 5 * size φ * (C * δ ^ a) := by
  by_cases hφ : φ = 0
  · simp [hφ]
  have hδ₀ := zero_lt_one.trans_le hδ
  have hφ₀ := size_pos hφ
  rw [induced_normalized hu hφ hδ, Real.norm_eq_abs, abs_mul,
    abs_of_pos (show 0 < δ ^ 5 * size φ by positivity)]
  exact mul_le_mul_of_nonneg_left (hb _ (unit_normalized hφ hδ hs) δ hδ₀ 0 0) (by positivity)

/-- Dilation of a smooth compactly supported unit test, bundled as a smooth test. -/
def rescaled (φ : PlaneTest) (hφ : UnitTest (fun t x ↦ φ (t, x)))
    {δ : ℝ} (hδ : 0 < δ) (s y : ℝ) : PlaneTest where
  toFun := (scaledTest (fun t x ↦ φ (t, x)) δ s y).uncurry
  contDiff' := by
    have hc : ContDiff ℝ ∞ φ := φ.contDiff
    unfold Function.uncurry scaledTest testSlice
    fun_prop
  hasCompactSupport' := by
    apply HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc.prod isCompact_Icc (s := Icc (s - δ ^ 2) (s + δ ^ 2))
        (t := Icc (y - δ) (y + δ)))
    intro p hp
    exact ⟨by_contra fun ht ↦ hp (hφ.scaledTest_time_zero hδ ht),
      by_contra fun hx ↦ hp (hφ.scaledTest_space_zero hδ hx)⟩
  tsupport_subset' := subset_univ _

theorem induced_rescaled {u : ℝ → ℝ → ℝ} (hu : Continuous u.uncurry)
    (φ : PlaneTest) (hφ : UnitTest (fun t x ↦ φ (t, x))) {δ : ℝ} (hδ : 0 < δ) (s y : ℝ) :
    inducedDistribution u (rescaled φ hφ hδ s y) =
      testPair u (fun t x ↦ φ (t, x)) δ s y :=
  inducedDistribution_apply hu _

end PlaneTest

end GPAM
