module

public import GPAM.Distribution
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# A fixed smooth test detecting a wave

We center the test at a point where the periodic wave is nonzero.
The test includes a factor of the wave, so its product with that wave
is everywhere nonnegative and has strictly positive mass.
-/

@[expose] public section
noncomputable section

open Real Set MeasureTheory
open scoped ContDiff Distributions

namespace GPAM.Threshold

def weightTest (f : ℝ → ℝ) (θ : ℝ) (φ : PlaneTest) (p : ℝ × ℝ) : ℝ :=
  per f (θ + p.2) * φ p

structure Detector (f : ℝ → ℝ) (θ : ℝ) (φ : PlaneTest) : Prop where
  unit : UnitTest (fun t x ↦ φ (t, x))
  support : ∀ p ∈ tsupport φ, ‖p‖ ≤ 1 / 8
  nonneg : 0 ≤ weightTest f θ φ
  pos : 0 < ∫ p, weightTest f θ φ p

variable {F f c : ℝ → ℝ}

private theorem wave_nonzero (h : RealBump F f c) : ∃ θ, per f θ ≠ 0 := by
  by_contra! hz
  have he : ∀ x, f x = 0 := by
    intro x
    by_cases hx : f x = 0
    · exact hx
    have hh := bump_interval_subset (h.support_f (subset_tsupport _ hx))
    rw [← per_eq_on h.support_f (by linarith [hh.1, pi_pos]) hh.2]
    exact hz x
  have hd := h.integral_f_sq
  simp only [he, zero_pow (by decide : 2 ≠ 0), intervalIntegral.integral_zero] at hd
  exact two_pi_pos.ne hd

theorem continuous_weightTest (h : RealBump F f c) (θ : ℝ) (φ : PlaneTest) :
    Continuous (weightTest f θ φ) :=
  ((per_smooth h.support_f h.smooth_f).continuous.comp
    (continuous_const.add continuous_snd)).mul φ.continuous

theorem compact_weightTest (f : ℝ → ℝ) (θ : ℝ) (φ : PlaneTest) :
    HasCompactSupport (weightTest f θ φ) :=
  φ.hasCompactSupport.mul_left (f := fun p : ℝ × ℝ => per f (θ + p.2))

theorem exists_detector (h : RealBump F f c) : ∃ θ φ, Detector f θ φ := by
  obtain ⟨θ,hθ⟩ := wave_nonzero h
  let B : ContDiffBump (0 : ℝ) := ⟨1 / 16, 1 / 8, by norm_num, by norm_num⟩
  let u := fun p : ℝ × ℝ ↦ B p.1 * B p.2 * per f (θ + p.2)
  have hc : ContDiff ℝ ∞ u := by
    unfold u
    have hb : ContDiff ℝ ∞ B := B.contDiff
    have hf := per_smooth h.support_f h.smooth_f
    fun_prop
  have hb (x : ℝ) (hx : B x ≠ 0) : ‖x‖ ≤ 1 / 8 := by
    have ha : x ∈ Function.support B := hx
    rw [B.support_eq, Metric.mem_ball, dist_zero_right] at ha
    exact ha.le
  have hs : tsupport u ⊆ {p | ‖p‖ ≤ 1 / 8} := by
    refine closure_minimal ?_ (isClosed_le continuous_norm continuous_const)
    intro p hp
    obtain ⟨⟨h₁,h₂⟩,_⟩ := (show (B p.1 ≠ 0 ∧ B p.2 ≠ 0) ∧ per f (θ + p.2) ≠ 0 by
      simpa only [u, Function.mem_support, mul_ne_zero_iff] using hp)
    exact norm_prod_le_iff.mpr ⟨hb _ h₁, hb _ h₂⟩
  have hcomp : HasCompactSupport u :=
    (isCompact_closedBall (0 : ℝ × ℝ) (1 / 8)).of_isClosed_subset (isClosed_tsupport _)
      (fun p hp => by rw [Metric.mem_closedBall, dist_zero_right]; exact hs hp)
  let φ : PlaneTest := ⟨u, hc, hcomp, subset_univ _⟩
  have hu : φ (0,0) ≠ 0 := by
    have h₀ : B 0 = 1 := B.one_of_mem_closedBall (Metric.mem_closedBall_self B.rIn_pos.le)
    change B 0 * B 0 * per f (θ + 0) ≠ 0
    simpa [h₀] using hθ
  have hφ : φ ≠ 0 := fun he => hu (by rw [he]; rfl)
  let a := (PlaneTest.size φ)⁻¹
  have ha : 0 < a := inv_pos.mpr (PlaneTest.size_pos hφ)
  let ψ : PlaneTest := a • φ
  have he (p : ℝ × ℝ) : ψ p = a * (B p.1 * B p.2 * per f (θ + p.2)) := rfl
  have hp : 0 ≤ weightTest f θ ψ := by
    intro p
    change 0 ≤ per f (θ + p.2) * ψ p
    rw [he, show ∀ z b : ℝ, z * (a * (b * z)) = a * b * z ^ 2 by intros; ring]
    exact mul_nonneg (mul_nonneg ha.le (mul_nonneg B.nonneg B.nonneg)) (sq_nonneg _)
  refine ⟨θ, ψ, ?_, ?_, hp, ?_⟩
  · have hh := PlaneTest.unit_normalized hφ (δ := 1) le_rfl
      (fun p h => (show ‖p‖ ≤ 1 / 8 from hs h).trans (by norm_num))
    have hn : PlaneTest.normalized φ 1 = fun t x => ψ (t, x) := by
      funext t x
      simp only [PlaneTest.normalized, one_pow, one_mul]
      rfl
    exact hn ▸ hh
  · exact fun p h => hs (closure_mono (s := Function.support ψ) (t := Function.support u)
      (fun q hq => (mul_ne_zero_iff.mp (show a * u q ≠ 0 from hq)).2) h)
  · apply (continuous_weightTest h θ ψ).integral_pos_of_hasCompactSupport_nonneg_nonzero
      (compact_weightTest f θ ψ) hp (x := (0,0))
    exact mul_ne_zero (show per f (θ + 0) ≠ 0 by simpa using hθ) (mul_ne_zero ha.ne' hu)

private theorem integral_affine (u : ℝ → ℝ) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    (∫ x, u x) = a * ∫ x, u (b + a * x) := by
  have he := integral_sub_right_eq_self (μ := volume) (fun x : ℝ => u (b + a * (x / a))) b
  simp only [mul_div_cancel₀ _ ha.ne', add_sub_cancel] at he
  rw [← show (∫ x, u (b + a * (x / a))) = a * ∫ x, u (b + a * x) by
        rw [Measure.integral_comp_div (fun x => u (b + a * x)), abs_of_pos ha, smul_eq_mul]]
  simpa only [mul_div_cancel₀ _ ha.ne'] using he

/-- Writing a parabolic pairing in the test coordinates removes the Jacobian. -/
theorem testPair_zoom (u φ : ℝ → ℝ → ℝ) {δ : ℝ} (hδ : 0 < δ) (s y : ℝ) :
    testPair u φ δ s y = ∫ t, ∫ x, u (s + δ ^ 2 * t) (y + δ * x) * φ t x := by
  rw [testPair, integral_affine _ (sq_pos_of_pos hδ) s, ← integral_const_mul]
  congr 1
  funext t
  rw [integral_affine _ hδ y, ← integral_const_mul, ← integral_const_mul]
  congr 1
  funext x
  rw [scaledTest, testSlice, add_sub_cancel_left, add_sub_cancel_left,
    mul_div_cancel_left₀ _ (sq_pos_of_pos hδ).ne', mul_div_cancel_left₀ _ hδ.ne']
  field_simp

end GPAM.Threshold
