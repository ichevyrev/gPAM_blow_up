module

public import GPAM.HolderBounds

/-!
# Convergence in parabolic Hölder regularity

The pointwise limit of a Hölder Cauchy sequence also gives its limit in
the uniform parabolic Hölder bound. The limit is independent of the exponent.
-/

@[expose] public section
noncomputable section

open Real Filter Topology

namespace GPAM

def holderLimit (g : ℕ → ℝ → ℝ → ℝ) (t x : ℝ) : ℝ := limUnder atTop (fun n => g n t x)

variable {a ε : ℝ} {g : ℕ → ℝ → ℝ → ℝ}

theorem tendsto_holderLimit
    (hc : ∀ η : ℝ, 0 < η → ∃ J : ℕ, ∀ m ≥ J, ∀ n ≥ J, ParabolicHolder (g n - g m) a η)
    (t x : ℝ) : Tendsto (fun n => g n t x) atTop (𝓝 (holderLimit g t x)) := by
  apply CauchySeq.tendsto_limUnder
  refine Metric.cauchySeq_iff.mpr ?_
  intro η hη
  obtain ⟨J, hJ⟩ := hc (η / 2) (half_pos hη)
  refine ⟨J, ?_⟩
  intro m hm n hn
  rw [Real.dist_eq]
  exact ((hJ n hn m hm).bound t x).trans_lt (half_lt_self hη)

theorem ParabolicHolder.of_tendsto {f : ℝ → ℝ → ℝ} {C : ℝ}
    (ht : ∀ t x, Tendsto (fun n => g n t x) atTop (𝓝 (f t x)))
    (hb : ∀ᶠ n in atTop, ParabolicHolder (g n) a C) : ParabolicHolder f a C := by
  constructor
  · intro t x
    exact le_of_tendsto (ht t x).abs (hb.mono fun _ h => h.bound t x)
  · intro t x s y
    exact le_of_tendsto ((ht t x).sub (ht s y)).abs (hb.mono fun _ h => h.holder t x s y)

theorem holderLimit_error {n : ℕ}
    (ht : ∀ t x, Tendsto (fun m => g m t x) atTop (𝓝 (holderLimit g t x)))
    (hb : ∀ᶠ m in atTop, ParabolicHolder (g n - g m) a ε) :
    ParabolicHolder (g n - holderLimit g) a ε :=
  ParabolicHolder.of_tendsto (g := fun m => g n - g m)
    (fun t x => tendsto_const_nhds.sub (ht t x)) hb

namespace RealBump

variable {F f c : ℝ → ℝ} (h : RealBump F f c) {p : ℝ}
include h

theorem holder_truncPotential_limit (hp : 1 < p) (hp' : p < 4 / 3) (hε : 0 < ε) :
    ∃ J : ℕ, ∀ T : ℝ, ∀ n ≥ J,
      ParabolicHolder (truncPotential F n T - holderLimit (fun m => truncPotential F m T))
        (2 - p) ε := by
  obtain ⟨J, hJ⟩ := h.holder_truncPotential_cauchy hp hp' hε
  refine ⟨J, ?_⟩
  intro T n hn
  apply holderLimit_error (g := fun m => truncPotential F m T) (n := n)
  · apply tendsto_holderLimit (a := 2 - p)
    intro η hη
    obtain ⟨K, hK⟩ := h.holder_truncPotential_cauchy hp hp' hη
    exact ⟨K, hK T⟩
  · filter_upwards [eventually_ge_atTop J] with m hm using hJ T m hm n hn

theorem holder_Q_limit {Q : ℕ → ℝ → ℝ → ℝ} {T : ℝ}
    (hp : 1 < p) (hp' : p < 4 / 3)
    (hc : ∀ η : ℝ, 0 < η → ∃ J : ℕ, ∀ m ≥ J, ∀ n ≥ J,
      let Y := (Q n - truncPotential F n T) - (Q m - truncPotential F m T)
      DerivativeBound Y η ∧ ∀ t x, |Y t x| ≤ η)
    (hε : 0 < ε) :
    ∃ J : ℕ, ∀ n ≥ J, ParabolicHolder (Q n - holderLimit Q) (2 - p) ε := by
  obtain ⟨J, hJ⟩ := h.holder_Q_cauchy hp hp' hc hε
  refine ⟨J, ?_⟩
  intro n hn
  apply holderLimit_error (n := n)
  · exact tendsto_holderLimit (a := 2 - p) (fun _ hη => h.holder_Q_cauchy hp hp' hc hη)
  · filter_upwards [eventually_ge_atTop J] with m hm using hJ m hm n hn

end RealBump
end GPAM
