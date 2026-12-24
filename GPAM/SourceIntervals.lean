module

public import GPAM.LocalData
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Exact dyadic source intervals

The interval of §3 translated to an arbitrary terminal time T. The
closed interval is the topological support of the mode coefficient,
and its interior is exactly the set where that coefficient is nonzero.
-/

@[expose] public section
noncomputable section

open Real Set Filter Topology MeasureTheory

namespace GPAM.SourceIntervals

def left (T : ℝ) (j : ℕ) : ℝ := T - (((j:ℝ) - 3/4) * log 2)⁻¹
def right (T : ℝ) (j : ℕ) : ℝ := T - (((j:ℝ) + 3/4) * log 2)⁻¹
def interval (T : ℝ) (j : ℕ) : Set ℝ := Icc (left T j) (right T j)

variable {j i k : ℕ} {T t : ℝ}

private theorem log_pos_two : 0 < log 2 := log_pos one_lt_two

private theorem left_pos (hj : 2 ≤ j) : 0 < ((j:ℝ)-3/4) * log 2 :=
  mul_pos (by linarith [show (2:ℝ) ≤ j by exact_mod_cast hj]) log_pos_two

private theorem right_pos (j : ℕ) : 0 < ((j:ℝ)+3/4) * log 2 :=
  mul_pos (by positivity) log_pos_two

theorem left_lt_right (T : ℝ) (hj : 2 ≤ j) : left T j < right T j := by
  rw [left,right,sub_lt_sub_iff_left,inv_lt_inv₀ (right_pos j) (left_pos hj)]
  exact mul_lt_mul_of_pos_right (by linarith) log_pos_two

theorem right_lt (T : ℝ) (j : ℕ) : right T j < T :=
  sub_lt_self _ (inv_pos.mpr (right_pos j))

theorem subset_band (T : ℝ) (hj : 2 ≤ j) :
    interval T j ⊆ Ico (T - (log 2)⁻¹) T := by
  have he : log 2 ≤ ((j:ℝ)-3/4)*log 2 :=
    le_mul_of_one_le_left log_pos_two.le (by linarith [show (2:ℝ) ≤ j by exact_mod_cast hj])
  exact fun _ ht => ⟨(sub_le_sub_left (inv_anti₀ log_pos_two he) T).trans ht.1,
    ht.2.trans_lt (right_lt T j)⟩

/-- Here the smooth transition is strictly between zero and one on (0,1).
This identifies the support exactly, including both endpoints. -/
theorem psi_ne_zero_iff (x : ℝ) : psi x ≠ 0 ↔ |x| < 3/4 := by
  rw [abs_lt]
  constructor
  · intro hx
    constructor
    · by_contra! h
      have hz : cutoffAngle x = 0 := by
        rw [cutoffAngle,smoothTransition.zero_of_nonpos (by linarith),mul_zero]
      exact hx (by rw [psi,hz,sin_zero,zero_mul])
    by_contra! h
    have hz : cutoffAngle (x-1) = π/2 := by
      rw [cutoffAngle,smoothTransition.one_of_one_le (by linarith),mul_one]
    exact hx (by rw [psi,hz,cos_pi_div_two,mul_zero])
  rintro ⟨hl,hu⟩
  apply ne_of_gt
  apply mul_pos
  · refine sin_pos_of_pos_of_lt_pi (mul_pos pi_div_two_pos
      (smoothTransition.pos_of_pos (by linarith))) ?_
    exact lt_of_le_of_lt (mul_le_of_le_one_right pi_div_two_pos.le
      (smoothTransition.le_one _)) (half_lt_self pi_pos)
  exact cos_pos_of_mem_Ioo
    ⟨(neg_lt_zero.mpr pi_div_two_pos).trans_le
      (mul_nonneg pi_div_two_pos.le (smoothTransition.nonneg _)),
    mul_lt_of_lt_one_right pi_div_two_pos (smoothTransition.lt_one_of_lt_one (by linarith))⟩

theorem weight_ne_zero_iff (hj : 2 ≤ j) (ht : t < T) :
    weight j (logRadius T t) ≠ 0 ↔ t ∈ Ioo (left T j) (right T j) := by
  rw [weight,psi_ne_zero_iff,logRadius_eq,left,right,mem_Ioo,sub_lt_comm,lt_sub_comm,
    lt_inv_comm₀ (sub_pos.mpr ht) (left_pos hj),inv_lt_comm₀ (right_pos j) (sub_pos.mpr ht),
    ← lt_div_iff₀ log_pos_two,← div_lt_iff₀ log_pos_two,abs_lt]
  constructor <;> rintro ⟨hl,hu⟩ <;> constructor <;> linarith

theorem support_modeCoeff (hk : 0 < k) (hj : 2 ≤ j) (T : ℝ) :
    Function.support (modeCoeff k j T) = Ioo (left T j) (right T j) := by
  ext t
  rw [Function.mem_support]
  by_cases ht : t < T
  · have ha : 0 < amplitude T t := mul_pos (radius_pos _ _) (by positivity)
    rw [modeCoeff_of_lt k j ht,← weight_ne_zero_iff hj ht,logRadius]
    exact ⟨fun h hz => h (by rw [hz,zero_pow hk.ne',mul_zero]),
      fun h => mul_ne_zero ha.ne' (pow_ne_zero _ h)⟩
  rw [modeCoeff_of_le k j (le_of_not_gt ht)]
  exact iff_of_false (by simp) (fun h => ht (h.2.trans (right_lt T j)))

theorem tsupport_modeCoeff (hk : 0 < k) (hj : 2 ≤ j) (T : ℝ) :
    tsupport (modeCoeff k j T) = interval T j := by
  rw [tsupport,support_modeCoeff hk hj,closure_Ioo (left_lt_right T hj).ne,interval]

/-- Every truncated field vanishes off the finite union of these intervals. -/
theorem truncations (F f c : ℝ → ℝ) (N : ℕ)
    (ht : t ∉ ⋃ j ∈ Finset.Icc 2 N, interval T j) (x : ℝ) :
    truncNoise f N T t x = 0 ∧ truncPotential F N T t x = 0 ∧
      truncCounterterm c N T t x = 0 ∧ truncZ F f c N T t x = 0 := by
  have hz (j : ℕ) (hj : j ∈ Finset.Icc 2 N) : modeCoeff 1 j T t = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    rw [tsupport_modeCoeff zero_lt_one (Finset.mem_Icc.mp hj).1]
    exact fun h => ht (mem_iUnion₂.mpr ⟨j,hj,h⟩)
  unfold truncNoise noiseTerm truncPotential truncCounterterm waves truncZ zTerm
  refine ⟨?_,?_,?_,?_⟩ <;> apply Finset.sum_eq_zero <;> intro j hj <;> simp [hz j hj]

/-- Both endpoints approach T as the dyadic index tends to infinity. -/
theorem tendsto_endpoints (T : ℝ) :
    Tendsto (left T) atTop (𝓝 T) ∧ Tendsto (right T) atTop (𝓝 T) := by
  have he (c : ℝ) :
      Tendsto (fun j : ℕ => T - (((j:ℝ) + c)*log 2)⁻¹) atTop (𝓝 T) := by
    have hu := (tendsto_atTop_add_const_right atTop c
      (tendsto_natCast_atTop_atTop (R := ℝ))).atTop_mul_const log_pos_two
    simpa only [sub_zero,Function.comp_def] using! (tendsto_inv_atTop_zero.comp hu).const_sub T
  exact ⟨by unfold left; simpa only [sub_eq_add_neg] using he (-(3/4)),he (3/4)⟩

/-- Only neighbours can overlap, even at their closed endpoints. -/
theorem separated (T : ℝ) (hj : 2 ≤ j) (hij : i + 1 < j) : right T i < left T j := by
  rw [right,left,sub_lt_sub_iff_left,inv_lt_inv₀ (left_pos hj) (right_pos i)]
  have he : (i:ℝ) + 2 ≤ j := by exact_mod_cast (show i + 2 ≤ j by omega)
  exact mul_lt_mul_of_pos_right (by linarith) log_pos_two

theorem overlap (hi : 2 ≤ i) (hj : 2 ≤ j)
    (ht : t ∈ interval T i) (hu : t ∈ interval T j) : i ≤ j + 1 ∧ j ≤ i + 1 :=
  ⟨le_of_not_gt (fun he => (separated T hi he).not_ge (ht.1.trans hu.2)),
    le_of_not_gt (fun he => (separated T hj he).not_ge (hu.1.trans ht.2))⟩

/-- The example in the figure caption, before translating time. -/
theorem after_cutoff_four (hj : 4 < j) : 0.6 < left 1 j := by
  have hj' : (5:ℝ) ≤ j := by exact_mod_cast (show 5 ≤ j by omega)
  rw [left,lt_sub_comm,inv_lt_iff_one_lt_mul₀ (left_pos (by omega))]
  nlinarith [log_two_gt_d9, mul_nonneg (sub_nonneg.mpr hj') log_pos_two.le]

/-- The distance is attained at the right endpoint. -/
theorem distance (T : ℝ) (hj : 2 ≤ j) :
    Metric.infDist T (interval T j) = (((j:ℝ)+3/4)*log 2)⁻¹ := by
  have hm : right T j ∈ interval T j := ⟨(left_lt_right T hj).le,le_rfl⟩
  apply le_antisymm
  · refine (Metric.infDist_le_dist_of_mem hm).trans_eq ?_
    rw [Real.dist_eq,abs_of_pos (sub_pos.mpr (right_lt T j)),right,sub_sub_cancel]
  refine (Metric.le_infDist ⟨_,hm⟩).mpr (fun t ht => ?_)
  rw [Real.dist_eq,abs_of_pos (sub_pos.mpr ((subset_band T hj ht).2))]
  exact le_sub_comm.mp ht.2

theorem length (T : ℝ) (hj : 2 ≤ j) :
    volume.real (interval T j) =
      (3/2) / (((j:ℝ) - 3/4) * ((j:ℝ) + 3/4) * log 2) := by
  have hp := left_pos hj
  have hr := log_pos_two
  have hl : 0 < (j:ℝ) - 3/4 := pos_of_mul_pos_left hp hr.le
  have hl' : 0 < (j:ℝ)*4 - 3 := by linarith
  rw [interval,volume_real_Icc_of_le (left_lt_right T hj).le,left,right]
  field_simp
  ring

/-- Two-sided bounds at every dyadic index j ≥ 2. -/
theorem orders (T : ℝ) (hj : 2 ≤ j) :
    1 / (2 * log 2) ≤ (j:ℝ) * Metric.infDist T (interval T j) ∧
    (j:ℝ) * Metric.infDist T (interval T j) ≤ 1 / log 2 ∧
    3 / (2 * log 2) ≤ (j:ℝ)^2 * volume.real (interval T j) ∧
    (j:ℝ)^2 * volume.real (interval T j) ≤ 2 / log 2 := by
  rw [distance T hj,length T hj]
  have hr := log_pos_two
  have hj' : (2:ℝ) ≤ j := by exact_mod_cast hj
  have hl : 0 < (j:ℝ) - 3/4 := by linarith
  have hl' : 0 < (j:ℝ)*4 - 3 := by linarith
  refine ⟨?_,?_,?_,?_⟩ <;> field_simp <;> nlinarith

end GPAM.SourceIntervals
