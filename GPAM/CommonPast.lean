module

public import GPAM.AdjustedSeed

/-! Agreement of the integrated noise and its centered product up to each
pre-explosion time. Only causality of the smooth correction is used here. -/

@[expose] public section
noncomputable section

open Filter Set Topology MeasureTheory
namespace GPAM

variable {F f c : ℝ → ℝ} {K : ℝ → ℝ → ℝ} {T t : ℝ}

theorem kernelConv_past (hK : ∀ τ < 0, K τ = 0)
    {u v : ℝ → ℝ → ℝ} (h : ∀ s ≤ t, u s = v s) (T : ℝ) :
    kernelConv K u T t = kernelConv K v T t := by
  funext x
  apply setIntegral_congr_fun (compact_sourceBand.measurableSet)
  intro p _
  dsimp only
  rcases le_or_gt (T + p.1) t with hl | hl
  · rw [h _ hl]
  rw [hK _ (sub_neg.mpr hl), Pi.zero_apply, zero_mul, zero_mul]

theorem RealBump.adjusted_stable (h : RealBump F f c)
    (hK : ∀ τ < 0, K τ = 0) (ht : t < T) :
    ∃ J : ℕ, ∀ n ≥ J, ∀ s ≤ t,
      adjustedPotential F f K n T s = adjustedPotential F f K J T s ∧
      ∀ y, ∀ v ≤ t, secondLevel f c n T (adjustedPotential F f K n T) s y v =
        secondLevel f c J T (adjustedPotential F f K J T) s y v := by
  obtain ⟨I, hi⟩ := heatPotential_stable ht F
  obtain ⟨L, hl⟩ := eventually_atTop.1 (h.eventually_truncations_eq_past ht)
  let J := max I L
  have he (n : ℕ) (hn : J ≤ n) (s : ℝ) (hs : s ≤ t) :
      adjustedPotential F f K n T s = adjustedPotential F f K J T s := by
    have hu : ∀ v ≤ s, truncNoise f n T v = truncNoise f J T v := by
      intro v hv
      have hv' := hv.trans hs
      rw [(hl n ((le_max_right ..).trans hn) v hv').1, (hl J (le_max_right ..) v hv').1]
    rw [adjustedPotential, adjustedPotential, Pi.sub_apply, Pi.sub_apply,
      hi n ((le_max_left ..).trans hn) s hs, hi J (le_max_left ..) s hs, kernelConv_past hK hu T]
  refine ⟨J, fun n hn s hs => ⟨he n hn s hs, ?_⟩⟩
  intro y v hv
  obtain ⟨hξ,_,hC,_⟩ := hl n ((le_max_right ..).trans hn) v hv
  obtain ⟨hξ',_,hC',_⟩ := hl J (le_max_right ..) v hv
  funext x
  rw [secondLevel, secondLevel, he n hn s hs, he n hn v hv, hξ, hξ', hC, hC']

theorem RealBump.adjusted_limit_past (h : RealBump F f c) (hK : BandKernel K)
    (hc : ∀ τ < 0, K τ = 0) (ht : t < T) :
    ∀ᶠ n in atTop, ∀ s ≤ t, adjustedPotential F f K n T s =
      (Negative.adjustedLimit F f c K T).Q s := by
  obtain ⟨J,hJ⟩ := h.adjusted_stable hc ht
  filter_upwards [eventually_ge_atTop J] with n hn s hs
  rw [(hJ n hn s hs).1]
  funext y
  refine tendsto_nhds_unique (f := fun m => adjustedPotential F f K m T s y)
    (tendsto_const_nhds.congr' ?_) (Negative.adjusted_tendsto h hK T s y)
  filter_upwards [eventually_ge_atTop J] with m hm using (congrFun (hJ m hm s hs).1 y).symm

end GPAM
