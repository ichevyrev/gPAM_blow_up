module

public import GPAM.ThresholdScale
public import GPAM.ThresholdTest

/-!
# Failure of the order −1 estimate at explosion

One smooth compactly supported unit test detects the driver at every
dyadic scale starting at index four. Even after multiplying the pairing
by the scale, the lower bound grows quadratically in the index.
-/

@[expose] public section
noncomputable section

open Real Set Filter MeasureTheory Topology

namespace GPAM.Threshold

variable {F f c : ℝ → ℝ} {θ T : ℝ} {φ : PlaneTest} {j : ℕ}

theorem peak_before (hj : 4 ≤ j) (T : ℝ) :
    peak T j + scale j ^ 2 < T :=
  (plateau hj (right_mem_Icc.mpr (by linarith [sq_nonneg (scale j)]))).1

private theorem peak_mem (d : Detector f θ φ) {p : ℝ × ℝ} (hp : φ p ≠ 0) (T : ℝ) (j : ℕ) :
    peak T j + scale j ^ 2 * p.1 ∈ Icc (peak T j - scale j ^ 2) (peak T j + scale j ^ 2) := by
  have ht : p.1 ∈ Icc (-1 : ℝ) 1 :=
    by_contra fun ht => hp (congrFun (d.unit.time_support p.1 ht) p.2)
  exact ⟨by nlinarith [mul_le_mul_of_nonneg_left ht.1 (sq_nonneg (scale j))],
    by nlinarith [mul_le_mul_of_nonneg_left ht.2 (sq_nonneg (scale j))]⟩

private def scaledCoeff (T : ℝ) (j : ℕ) (p : ℝ × ℝ) : ℝ :=
  modeCoeff 1 j T (peak T j + scale j ^ 2 * p.1)

private theorem scaledCoeff_eq (d : Detector f θ φ) (hj : 4 ≤ j) {p : ℝ × ℝ}
    (hp : φ p ≠ 0) :
    scaledCoeff T j p = amplitude T (peak T j + scale j ^ 2 * p.1) := by
  obtain ⟨ht,hy⟩ := plateau hj (peak_mem d hp T j)
  rw [scaledCoeff, modeCoeff_of_lt _ _ ht, ← logRadius, weight_one hy, one_pow, mul_one]

private theorem integrable_zoom (h : RealBump F f c) (hj : 4 ≤ j) :
    Integrable (fun p ↦ scaledCoeff T j p * weightTest f θ φ p) := by
  have hc : Continuous (scaledCoeff T j) :=
    (contDiff_modeCoeff (k := 1) zero_lt_one (show 2 ≤ j by omega) T).continuous.comp
      (continuous_const.add (continuous_const.mul continuous_fst))
  exact (hc.mul (continuous_weightTest h θ φ)).integrable_of_hasCompactSupport
    ((compact_weightTest f θ φ).mul_left (f := scaledCoeff T j))

private theorem zoom (h : RealBump F f c) (d : Detector f θ φ) (hj : 4 ≤ j) (T : ℝ) :
    noiseDistribution f T (φ.rescaled d.unit (scale_pos j) (peak T j) (scale j * θ)) =
      ∫ p, scaledCoeff T j p * weightTest f θ φ p := by
  rw [(h.distributions_rescaled T φ d.unit (scale_pos j) (peak T j) (scale j * θ)).1,
    (h.pairingLimits_before d.unit (scale_pos j) (peak_before hj T) (scale j * θ)).1,
    testPair_zoom _ _ (scale_pos j), Measure.volume_eq_prod,
    integral_prod _ (integrable_zoom h hj)]
  congr 1
  funext t
  congr 1
  funext x
  by_cases hp : φ (t,x) = 0
  · simp only [hp, weightTest, mul_zero]
  have hy := (plateau hj (peak_mem d hp T j)).2
  rw [scaledCoeff_eq d hj hp, noise, oscillation_one (by omega) hy,
    ← mul_add, scale, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul,
    weightTest, mul_assoc]

/-- At scale `2⁻ʲ` the rescaled pairing is at least a positive constant
times `2^j * (j * log 2)^2`. -/
theorem detector_lower (h : RealBump F f c) (d : Detector f θ φ) (hj : 4 ≤ j) (T : ℝ) :
    ((2 : ℝ) ^ j * (((j : ℝ) * log 2) ^ 2 / 8)) * (∫ p, weightTest f θ φ p) ≤
      noiseDistribution f T (φ.rescaled d.unit (scale_pos j) (peak T j) (scale j * θ)) := by
  have hi : Integrable (weightTest f θ φ) := (continuous_weightTest h θ φ).integrable_of_hasCompactSupport
    (compact_weightTest f θ φ)
  rw [zoom h d hj, ← integral_const_mul]
  refine integral_mono (hi.const_mul _) (integrable_zoom h hj) ?_
  intro p
  by_cases hp : φ p = 0
  · simp [weightTest, hp]
  exact mul_le_mul_of_nonneg_right
    ((amplitude_lower hj (peak_mem d hp T j)).trans_eq (scaledCoeff_eq d hj hp).symm)
    (d.nonneg p)

theorem tendsto_scale : Tendsto scale atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)

theorem tendsto_peak (T : ℝ) : Tendsto (peak T) atTop (𝓝 T) := by
  have ha : Tendsto (fun j : ℕ ↦ (j : ℝ) * log 2) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (log_pos one_lt_two)
  simpa only [sub_zero, Function.comp_def, peak] using! (tendsto_inv_atTop_zero.comp ha).const_sub T

/-- A fixed test, with centers converging to the point `(T,0)`, violates
the order −1 estimate by an unbounded factor. -/
theorem detector_diverges (h : RealBump F f c) (d : Detector f θ φ) (T : ℝ) :
    Tendsto (fun j ↦ scale j * noiseDistribution f T
      (φ.rescaled d.unit (scale_pos j) (peak T j) (scale j * θ))) atTop atTop := by
  have ha : Tendsto (fun j : ℕ ↦ (j : ℝ) * log 2) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (log_pos one_lt_two)
  have he := (((tendsto_pow_atTop (n := 2) (by decide)).comp ha).atTop_mul_const
      (show 0 < (8 : ℝ)⁻¹ by norm_num)).atTop_mul_const d.pos
  refine tendsto_atTop_mono' atTop ?_ he
  filter_upwards [eventually_ge_atTop 4] with j hj
  simpa only [scale, Function.comp_apply, ← div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ (by positivity :
    (2 : ℝ) ^ j ≠ 0), one_mul] using!
      mul_le_mul_of_nonneg_left (detector_lower h d hj T) (scale_pos j).le

end GPAM.Threshold

namespace GPAM.RealBump

open Threshold

variable {F f c : ℝ → ℝ} (h : RealBump F f c)
include h

/-- The order −1 estimate fails arbitrarily close to explosion on a single
smooth test, even when the testing cylinder lies strictly in the past. -/
theorem noise_not_order_neg_one :
    ∃ φ : PlaneTest, ∃ hφ : UnitTest (fun t x ↦ φ (t, x)),
      (∀ p ∈ tsupport φ, ‖p‖ ≤ 1 / 8) ∧
      ∀ T ρ : ℝ, 0 < ρ → ∀ C : ℝ, ∃ δ : ℝ, ∃ hδ : 0 < δ, ∃ s y : ℝ,
        δ ≤ 1 ∧ δ < ρ ∧ T - ρ < s - δ ^ 2 ∧ s + δ ^ 2 < T ∧ |y| < ρ ∧
          C * δ⁻¹ < |noiseDistribution f T (φ.rescaled hφ hδ s y)| := by
  obtain ⟨θ,φ,d⟩ := exists_detector h
  refine ⟨φ,d.unit,d.support,fun T ρ hρ C => ?_⟩
  have ht : Tendsto (fun j ↦ peak T j - scale j ^ 2) atTop (𝓝 T) := by
    simpa using (tendsto_peak T).sub (tendsto_scale.pow 2)
  have hy : Tendsto (fun j ↦ |scale j * θ|) atTop (𝓝 0) := by
    simpa using (tendsto_scale.mul_const θ).abs
  obtain ⟨j,hj,hδ,hδ',hs,hx,hb⟩ := ((eventually_ge_atTop 4).and
    ((tendsto_scale.eventually (gt_mem_nhds zero_lt_one)).and
    ((tendsto_scale.eventually (gt_mem_nhds hρ)).and
    ((ht.eventually (lt_mem_nhds (sub_lt_self T hρ))).and
    ((hy.eventually (gt_mem_nhds hρ)).and
    ((detector_diverges h d T).eventually (eventually_gt_atTop C))))))).exists
  refine ⟨scale j,scale_pos j,peak T j,scale j * θ,hδ.le,hδ',hs,peak_before hj T,hx,?_⟩
  rw [← div_eq_mul_inv, div_lt_iff₀ (scale_pos j), mul_comm]
  exact hb.trans_le (mul_le_mul_of_nonneg_left (le_abs_self _) (scale_pos j).le)

end GPAM.RealBump
