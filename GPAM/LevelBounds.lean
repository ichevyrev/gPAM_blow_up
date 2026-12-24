module

public import GPAM.LevelAssembly
public import GPAM.FrozenTime
public import GPAM.CenterLimits

/-!
# The second estimate given control of the smooth remainder

For a candidate family `Qᴺ`, assume just the derivative estimates on
`Yᴺ = Qᴺ - Wᴺ` used in §3 of `counterexample.tex`. The bound and convergence
of the second level then follow uniformly over all centers and unit tests.
Identifying such a family by convolution with the singular heat kernel is a
separate problem.
-/

public section

open Filter Topology

namespace GPAM.RealBump

variable {F f c : ℝ → ℝ} (h : RealBump F f c) {p B T : ℝ}
include h

/-- Uniform in the truncation and the terminal time. -/
theorem secondLevel_bounds (hp : 1 < p) (hp' : p < 4 / 3) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T : ℝ) (N : ℕ) (Q : ℝ → ℝ → ℝ),
      DerivativeBound (Q - truncPotential F N T) B →
      CenteredBound (secondLevel f c N T Q) (2 - 2 * p) C := by
  obtain ⟨A, hA, ha⟩ := h.frozen_time_bounds
  obtain ⟨C, hC, hc⟩ := h.assemble_level_bound hp hp' hB hA
  exact ⟨C, hC, fun T N Q hQ => hc T N Q hQ (fun y => ha T y N)⟩

variable {Q : ℕ → ℝ → ℝ → ℝ}

/-- Convergence requires only uniform Cauchy control of the derivatives of the remainder. -/
theorem secondLevel_cauchy (hp : 1 < p) (hp' : p < 4 / 3) (hB : 0 < B)
    (hu : ∀ n, DerivativeBound (Q n - truncPotential F n T) B)
    (hc : ∀ η : ℝ, 0 < η → ∃ J : ℕ, ∀ m ≥ J, ∀ n ≥ J,
      DerivativeBound ((Q n - truncPotential F n T) - (Q m - truncPotential F m T)) η) :
    CenteredCauchy (fun n => secondLevel f c n T (Q n)) (2 - 2 * p) := by
  intro ε hε
  obtain ⟨A, hA, ha⟩ := h.frozen_time_bounds
  obtain ⟨η, hη, I, hi⟩ := h.assemble_level_tail hp hp' hB hA hε
  obtain ⟨J, hj⟩ := h.frozen_time_cauchy hη
  obtain ⟨K, hk⟩ := hc η hη
  refine ⟨max I (max J K), ?_⟩
  intro m hm n hn
  obtain ⟨hmI, hmJK⟩ := max_le_iff.mp hm
  obtain ⟨hnI, hnJK⟩ := max_le_iff.mp hn
  obtain ⟨hmJ, hmK⟩ := max_le_iff.mp hmJK
  obtain ⟨hnJ, hnK⟩ := max_le_iff.mp hnJK
  exact hi T m hmI n hnI (Q n) (Q m) (hu n) (hk m hmK n hnK)
    (fun y => ha T y n) (fun y => hj T y m hmJ n hnJ)

/-- Uniform convergence of the second-level pairings under the same hypotheses. -/
theorem secondLevel_limits (hp : 1 < p) (hp' : p < 4 / 3) (hB : 0 < B)
    (hu : ∀ n, DerivativeBound (Q n - truncPotential F n T) B)
    (hc : ∀ η : ℝ, 0 < η → ∃ J : ℕ, ∀ m ≥ J, ∀ n ≥ J,
      DerivativeBound ((Q n - truncPotential F n T) - (Q m - truncPotential F m T)) η)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ J : ℕ, ∀ n ≥ J, ∀ φ : ℝ → ℝ → ℝ, UnitTest φ → ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ s y : ℝ,
      |testPair (secondLevel f c n T (Q n) s y) φ δ s y -
        pairingLimit (fun m => secondLevel f c m T (Q m) s y) φ δ s y| ≤
          ε * δ ^ (2 - 2 * p) := by
  obtain ⟨_, _, hb⟩ := h.secondLevel_bounds hp hp' hB
  exact (h.secondLevel_cauchy hp hp' hB hu hc).uniform_limit
    (fun n => (hb T n (Q n) (hu n)).continuous) hε

end GPAM.RealBump
