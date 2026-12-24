module

public import GPAM.Bounds

/-!
# Limits of the parabolic pairings

Real completeness gives a limit for each test. The uniform Cauchy bound then
passes to that limit with the same power of the test scale.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Real Topology

namespace GPAM

variable {g k φ : ℝ → ℝ → ℝ} {δ : ℝ}

theorem testPair_sub (hg : Continuous g.uncurry) (hk : Continuous k.uncurry)
    (hφ : UnitTest φ) (hδ : 0 < δ) (s y : ℝ) :
    testPair (g - k) φ δ s y = testPair g φ δ s y - testPair k φ δ s y := by
  unfold testPair
  simp_rw [Pi.sub_apply, sub_mul, integral_sub (hφ.integrable_space hg hδ s y _)
    (hφ.integrable_space hk hδ s y _)]
  exact integral_sub (hφ.integrable_time hg hδ s y) (hφ.integrable_time hk hδ s y)

/-- The limiting value at one parabolically rescaled test. -/
def pairingLimit (g : ℕ → ℝ → ℝ → ℝ) (φ : ℝ → ℝ → ℝ) (δ s y : ℝ) : ℝ :=
  limUnder atTop (fun N => testPair (g N) φ δ s y)

variable {u : ℕ → ℝ → ℝ → ℝ} {a : ℝ}

/-- Convergence in the testing bound for an individual continuous family. -/
theorem tendsto_testPair (hu : ∀ n, Continuous (u n).uncurry)
    (hc : ∀ ε : ℝ, 0 < ε → ∃ J : ℕ, ∀ m ≥ J, ∀ n ≥ J, TestBound (u n - u m) a ε)
    (hφ : UnitTest φ) (hδ : 0 < δ) (s y : ℝ) :
    Tendsto (fun n => testPair (u n) φ δ s y) atTop (𝓝 (pairingLimit u φ δ s y)) := by
  apply CauchySeq.tendsto_limUnder
  refine Metric.cauchySeq_iff.mpr ?_
  intro ε hε
  have ha := rpow_pos_of_pos hδ a
  obtain ⟨J, hJ⟩ := hc ((ε / 2) / δ ^ a) (by positivity)
  refine ⟨J, ?_⟩
  intro m hm n hn
  rw [Real.dist_eq, ← testPair_sub (hu m) (hu n) hφ hδ]
  apply (hJ n hn m hm φ hφ δ hδ s y).trans_lt
  rw [div_mul_cancel₀ _ ha.ne']
  exact half_lt_self hε

theorem testPair_limit_error {ε : ℝ} {J n : ℕ}
    (hu : ∀ m, Continuous (u m).uncurry)
    (hc : ∀ m ≥ J, TestBound (u n - u m) a ε)
    (hφ : UnitTest φ) (hδ : 0 < δ) (s y : ℝ)
    (ht : Tendsto (fun m => testPair (u m) φ δ s y) atTop (𝓝 (pairingLimit u φ δ s y))) :
    |testPair (u n) φ δ s y - pairingLimit u φ δ s y| ≤ ε * δ ^ a := by
  apply le_of_tendsto ((tendsto_const_nhds.sub ht).abs)
  filter_upwards [eventually_ge_atTop J] with m hm
  rw [← testPair_sub (hu n) (hu m) hφ hδ]
  exact hc m hm φ hφ δ hδ s y

namespace RealBump

variable {F f c : ℝ → ℝ} (h : RealBump F f c) {p : ℝ}
include h

/-- Both limits exist, including on tests crossing the explosion time. -/
theorem tendsto_truncations (T : ℝ) (hφ : UnitTest φ) (hδ : 0 < δ) (s y : ℝ) :
    Tendsto (fun n => testPair (truncNoise f n T) φ δ s y) atTop
      (𝓝 (pairingLimit (fun n => truncNoise f n T) φ δ s y)) ∧
    Tendsto (fun n => testPair (truncZ F f c n T) φ δ s y) atTop
      (𝓝 (pairingLimit (fun n => truncZ F f c n T) φ δ s y)) := by
  have hc {ε : ℝ} (hε : 0 < ε) := h.truncation_cauchy (p := 5 / 4) (by norm_num) (by norm_num) hε
  constructor
  · apply tendsto_testPair (a := -(5 / 4)) (fun n => (h.smooth_truncNoise n T).continuous) _ hφ hδ
    intro ε hε
    obtain ⟨J, hJ⟩ := hc hε
    exact ⟨J, fun m hm n hn => (hJ T m hm n hn).1⟩
  · apply tendsto_testPair (a := 2 - 2 * (5 / 4)) (fun n => (h.smooth_truncZ n T).continuous) _ hφ hδ
    intro ε hε
    obtain ⟨J, hJ⟩ := hc hε
    exact ⟨J, fun m hm n hn => (hJ T m hm n hn).2⟩

/-- Uniform convergence of both test pairings in the stated scale exponents.
The limit functions are independent of the choice of `p`. -/
theorem truncation_limits (hp : 1 < p) (hp' : p < 4 / 3) {ε : ℝ} (hε : 0 < ε) :
    ∃ J : ℕ, ∀ T : ℝ, ∀ n ≥ J, ∀ φ : ℝ → ℝ → ℝ, UnitTest φ → ∀ δ : ℝ, 0 < δ → ∀ s y : ℝ,
      |testPair (truncNoise f n T) φ δ s y - pairingLimit (fun m => truncNoise f m T) φ δ s y| ≤
        ε * δ ^ (-p) ∧
      |testPair (truncZ F f c n T) φ δ s y - pairingLimit (fun m => truncZ F f c m T) φ δ s y| ≤
        ε * δ ^ (2 - 2 * p) := by
  obtain ⟨J, hJ⟩ := h.truncation_cauchy hp hp' hε
  refine ⟨J, ?_⟩
  intro T n hn φ hφ δ hδ s y
  obtain ⟨h₁, h₂⟩ := h.tendsto_truncations T hφ hδ s y
  exact ⟨testPair_limit_error (fun m => (h.smooth_truncNoise m T).continuous)
      (fun m hm => (hJ T m hm n hn).1) hφ hδ s y h₁,
    testPair_limit_error (fun m => (h.smooth_truncZ m T).continuous)
      (fun m hm => (hJ T m hm n hn).2) hφ hδ s y h₂⟩

end RealBump
end GPAM
