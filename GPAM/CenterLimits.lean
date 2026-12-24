module

public import GPAM.Centered

/-!
# Limits for base-point dependent pairings

Uniform Cauchy estimates pass to the limit at each test and retain their
uniformity in the center and the scale.
-/

@[expose] public section
noncomputable section

open Real Filter Topology

namespace GPAM

variable {u : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ} {a : ℝ}

/-- The Cauchy estimate on all positive scales up to one. -/
def CenteredCauchy (u : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ) (a : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ J : ℕ, ∀ m ≥ J, ∀ n ≥ J, CenteredBound (u n - u m) a ε

namespace CenteredCauchy

theorem tendsto (h : CenteredCauchy u a) (hc : ∀ n s y, Continuous (u n s y).uncurry)
    {φ : ℝ → ℝ → ℝ} (hφ : UnitTest φ) {δ : ℝ} (hδ : 0 < δ) (hd : δ ≤ 1) (s y : ℝ) :
    Tendsto (fun n => testPair (u n s y) φ δ s y) atTop
      (𝓝 (pairingLimit (fun n => u n s y) φ δ s y)) := by
  apply CauchySeq.tendsto_limUnder
  refine Metric.cauchySeq_iff.mpr ?_
  intro ε hε
  obtain ⟨J, hJ⟩ := h ((ε / 2) / δ ^ a) (by positivity)
  refine ⟨J, ?_⟩
  intro m hm n hn
  rw [Real.dist_eq, ← testPair_sub (hc m s y) (hc n s y) hφ hδ]
  apply ((hJ n hn m hm).bound φ hφ δ hδ hd s y).trans_lt
  rw [div_mul_cancel₀ _ (rpow_pos_of_pos hδ a).ne']
  exact half_lt_self hε

theorem uniform_limit (h : CenteredCauchy u a) (hc : ∀ n s y, Continuous (u n s y).uncurry)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ J : ℕ, ∀ n ≥ J, ∀ φ : ℝ → ℝ → ℝ, UnitTest φ → ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ s y : ℝ,
      |testPair (u n s y) φ δ s y - pairingLimit (fun m => u m s y) φ δ s y| ≤
        ε * δ ^ a := by
  obtain ⟨J, hJ⟩ := h ε hε
  refine ⟨J, ?_⟩
  intro n hn φ hφ δ hδ hd s y
  apply le_of_tendsto ((tendsto_const_nhds.sub (h.tendsto hc hφ hδ hd s y)).abs)
  filter_upwards [eventually_ge_atTop J] with m hm
  rw [← testPair_sub (hc n s y) (hc m s y) hφ hδ]
  exact (hJ m hm n hn).bound φ hφ δ hδ hd s y

end CenteredCauchy
end GPAM
