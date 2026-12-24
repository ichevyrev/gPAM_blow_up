module

public import GPAM.HeatBounds
public import GPAM.HolderLimits

/-!
# Parabolic Hölder convergence of the heat potential

The same dyadic cutoff works for every terminal time. The limit and each
truncation have uniformly bounded `(2-p)`-Hölder norms in parabolic distance.
-/

public section

open Filter Topology

namespace GPAM.RealBump

variable {F f c : ℝ → ℝ} (h : RealBump F f c) {p ε : ℝ}
include h

theorem heat_holder_bound (hp : 1 < p) (hp' : p < 4 / 3) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T : ℝ) (N : ℕ),
      ParabolicHolder (heatPotential F N T) (2 - p) C := by
  obtain ⟨B, hB, hb⟩ := h.heatPotential_bounds
  obtain ⟨C, hC, hc⟩ := h.holder_Q hp hp' hB
  exact ⟨C, hC, fun T N => hc T N _ (hb T N).1 (hb T N).2⟩

theorem heat_holder_cauchy (hp : 1 < p) (hp' : p < 4 / 3) (hε : 0 < ε) :
    ∃ J : ℕ, ∀ T : ℝ, ∀ m ≥ J, ∀ n ≥ J,
      ParabolicHolder (heatPotential F n T - heatPotential F m T) (2 - p) ε := by
  obtain ⟨I, hi⟩ := h.holder_Q_tail hp hp' hε
  obtain ⟨J, hj⟩ := h.heatPotential_cauchy (show 0 < ε / 4 by positivity)
  refine ⟨max I J, ?_⟩
  intro T m hm n hn
  obtain ⟨hmI, hmJ⟩ := max_le_iff.mp hm
  obtain ⟨hnI, hnJ⟩ := max_le_iff.mp hn
  obtain ⟨hd, hb⟩ := hj T m hmJ n hnJ
  exact hi T m hmI n hnI (heatPotential F n T) (heatPotential F m T) hd hb

theorem tendsto_heatPotential (T t x : ℝ) :
    Tendsto (fun n => heatPotential F n T t x) atTop
      (𝓝 (holderLimit (fun m => heatPotential F m T) t x)) := by
  apply tendsto_holderLimit (a := 2 - 5 / 4)
  intro η hη
  obtain ⟨J, hJ⟩ := h.heat_holder_cauchy (p := 5 / 4) (by norm_num) (by norm_num) hη
  exact ⟨J, hJ T⟩

/-- Uniform convergence in the parabolic Hölder bound from §3. -/
theorem heat_holder_limit (hp : 1 < p) (hp' : p < 4 / 3) (hε : 0 < ε) :
    ∃ J : ℕ, ∀ T : ℝ, ∀ n ≥ J,
      ParabolicHolder (heatPotential F n T - holderLimit (fun m => heatPotential F m T))
        (2 - p) ε := by
  obtain ⟨J, hJ⟩ := h.heat_holder_cauchy hp hp' hε
  refine ⟨J, ?_⟩
  intro T n hn
  apply holderLimit_error (g := fun m => heatPotential F m T) (n := n) (h.tendsto_heatPotential T)
  filter_upwards [eventually_ge_atTop J] with m hm using hJ T m hm n hn

theorem heat_limit_holder (hp : 1 < p) (hp' : p < 4 / 3) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ,
      ParabolicHolder (holderLimit (fun m => heatPotential F m T)) (2 - p) C := by
  obtain ⟨C, hC, hc⟩ := h.heat_holder_bound hp hp'
  exact ⟨C, hC, fun T => ParabolicHolder.of_tendsto (h.tendsto_heatPotential T)
    (Eventually.of_forall (hc T))⟩

end GPAM.RealBump
