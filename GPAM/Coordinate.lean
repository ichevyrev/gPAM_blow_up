module

public import GPAM.Distribution
public import GPAM.HeatBounds

/-! The spatially decorated negative symbol X Ξ. Re-centering its
distribution costs exactly one parabolic scale. -/

@[expose] public section
noncomputable section

open Real Filter Set Topology MeasureTheory

namespace GPAM

def coordinate (g : ℝ → ℝ → ℝ) (_s y t x : ℝ) := (x-y) * g t x
def weightedTest (φ : ℝ → ℝ → ℝ) (t x : ℝ) := x / 8 * φ t x

theorem UnitTest.weighted {φ : ℝ → ℝ → ℝ} (h : UnitTest φ) : UnitTest (weightedTest φ) := by
  have hx : DerivativeBound (fun _ x => x) 1 :=
    ⟨continuous_snd, fun _ => differentiable_const _, fun _ => contDiff_id,
      by simp, by simp, by simp⟩
  unfold weightedTest
  simpa only [scaledIncrement, zero_add, one_mul, sub_zero, mul_one]
    using hx.scaled_unitTest zero_lt_one zero_lt_one le_rfl 0 0 h

theorem coordinate_pair (g φ : ℝ → ℝ → ℝ) {δ : ℝ} (hδ : 0 < δ) (s y : ℝ) :
    testPair (coordinate g s y) φ δ s y = 8 * δ * testPair g (weightedTest φ) δ s y := by
  rw [testPair, testPair, ← integral_const_mul]
  congr 1
  funext t
  rw [← integral_const_mul]
  congr 1
  funext x
  unfold coordinate scaledTest testSlice weightedTest
  field_simp

theorem coordinate_continuous {g : ℝ → ℝ → ℝ} (hg : Continuous g.uncurry) (s y : ℝ) :
    Continuous (coordinate g s y).uncurry :=
  (continuous_snd.sub continuous_const).mul hg

theorem TestBound.coordinate_bound {g : ℝ → ℝ → ℝ} {a C : ℝ} (hb : TestBound g a C)
    (hg : Continuous g.uncurry) : CenteredBound (coordinate g) (1+a) (8*C) := by
  refine ⟨coordinate_continuous hg, ?_⟩
  intro φ hφ δ hδ _ s y
  rw [coordinate_pair _ _ hδ, abs_mul, abs_of_pos (by positivity : 0 < 8 * δ)]
  refine (mul_le_mul_of_nonneg_left (hb _ hφ.weighted δ hδ s y) (by positivity)).trans_eq ?_
  rw [Real.rpow_add hδ, Real.rpow_one]
  ring

def xNoise (f : ℝ → ℝ) (N : ℕ) (T : ℝ) :=
  inducedDistribution (coordinate (truncNoise f N T) 0 0)

def xNoiseLimit (f : ℝ → ℝ) (T : ℝ) : PlaneDistribution :=
  limUnder atTop (fun N => xNoise f N T)

namespace RealBump

variable {F f c : ℝ → ℝ} (h : RealBump F f c) {p : ℝ}
include h

theorem coordinate_bounds (hp : 1 < p) (hp' : p < 4 / 3) :
    ∃ C : ℝ, 0 < C ∧ ∀ T N,
      CenteredBound (coordinate (truncNoise f N T)) (1-p) C := by
  obtain ⟨C,hC,hb⟩ := h.truncation_bounds hp hp'
  rw [sub_eq_add_neg]
  exact ⟨8*C, by positivity, fun T N =>
    (hb T N).1.coordinate_bound (h.smooth_truncNoise N T).continuous⟩

theorem coordinate_cauchy (T : ℝ) (hp : 1 < p) (hp' : p < 4 / 3) :
    CenteredCauchy (fun N => coordinate (truncNoise f N T)) (1-p) := by
  intro ε hε
  obtain ⟨J,hJ⟩ := h.truncation_cauchy hp hp' (show 0 < ε / 8 by positivity)
  refine ⟨J, fun m hm n hn => ?_⟩
  have he := (hJ T m hm n hn).1.coordinate_bound
    ((h.smooth_truncNoise n T).continuous.sub (h.smooth_truncNoise m T).continuous)
  rw [show 8 * (ε/8) = ε by ring, ← sub_eq_add_neg] at he
  convert he using 1
  funext s y t x
  simp only [coordinate, Pi.sub_apply, mul_sub]

theorem tendsto_xNoise (T : ℝ) :
    Tendsto (fun n => xNoise f n T) atTop (𝓝 (xNoiseLimit f T)) := by
  apply tendsto_nhds_limUnder
  apply distributional_limit
  · intro φ
    by_cases hφ : φ = 0
    · exact ⟨0, by simp [hφ]⟩
    obtain ⟨δ, hδ, hs⟩ := φ.exists_radius
    have hu := PlaneTest.unit_normalized hφ hδ hs
    have hd := zero_lt_one.trans_le hδ
    have hi := (h.tendsto_truncations T hu.weighted hd 0 0).1
    refine ⟨_, ((hi.const_mul (8 * δ)).const_mul (δ^5 * φ.size)).congr (fun n => ?_)⟩
    rw [xNoise, PlaneTest.induced_normalized
      (coordinate_continuous (h.smooth_truncNoise n T).continuous _ _) hφ hδ,
      coordinate_pair _ _ hd]
  intro δ hδ
  obtain ⟨C, hC, hb⟩ := h.truncation_bounds (p := 5/4) (by norm_num) (by norm_num)
  have hd := zero_lt_one.trans_le hδ
  refine ⟨δ^5 * (8 * δ * (C * δ^(-(5/4 : ℝ)))), ?_⟩
  intro φ hs n
  by_cases hφ : φ = 0
  · simp [hφ]
  have hu := PlaneTest.unit_normalized hφ hδ hs
  have hp := PlaneTest.size_pos hφ
  rw [xNoise, PlaneTest.induced_normalized
    (coordinate_continuous (h.smooth_truncNoise n T).continuous _ _) hφ hδ,
    coordinate_pair _ _ hd, Real.norm_eq_abs, abs_mul,
    abs_of_pos (by positivity : 0 < δ^5 * φ.size), abs_mul, abs_of_pos (by positivity : 0 < 8 * δ)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    ((hb T n).1 _ hu.weighted _ hd 0 0) (by positivity)) (by positivity)).trans_eq ?_
  ring

theorem coordinate_distribution (n : ℕ) (T s y : ℝ) :
    inducedDistribution (coordinate (truncNoise f n T) s y) =
      xNoise f n T - y • inducedDistribution (truncNoise f n T) := by
  have he : coordinate (truncNoise f n T) s y =
      coordinate (truncNoise f n T) 0 0 - y • truncNoise f n T := by
    funext t x
    simp [coordinate, sub_mul]
  have hc := (h.smooth_truncNoise n T).continuous
  rw [he, inducedDistribution_sub (coordinate_continuous hc 0 0) (show Continuous (y • truncNoise f n T).uncurry from hc.const_smul y),
    inducedDistribution_smul]
  rfl

theorem tendsto_coordinate (T s y : ℝ) :
    Tendsto (fun n => inducedDistribution (coordinate (truncNoise f n T) s y)) atTop
      (𝓝 (xNoiseLimit f T - y • noiseDistribution f T)) := by
  simp_rw [h.coordinate_distribution]
  exact (h.tendsto_xNoise T).sub ((h.tendsto_distributions T).1.const_smul y)

end RealBump
end GPAM
