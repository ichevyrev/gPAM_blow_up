module

public import GPAM.Frozen
public import GPAM.Multiplier

/-!
# Time derivatives of the spatial potential

The factor `n⁻²` makes every fixed time derivative of the truncated potential
uniformly Cauchy, simultaneously in time and angle. For the smooth increment
estimate, the spatial coordinate of the potential is held fixed.
-/

public section

open Real
open scoped ContDiff

namespace GPAM

variable {F f c : ℝ → ℝ}

private theorem smooth_time_potentialTerm {j : ℕ} (hj : 2 ≤ j) (T y : ℝ) :
    ContDiff ℝ ∞ (fun t ↦ potentialTerm F T j t y) :=
  ((contDiff_modeCoeff zero_lt_one hj T).div_const _).mul contDiff_const

theorem smooth_time_truncW (F : ℝ → ℝ) (N : ℕ) (T y : ℝ) :
    ContDiff ℝ ∞ (fun t ↦ truncW F N T t y) := by
  change ContDiff ℝ ∞ (fun t ↦ ∑ j ∈ Finset.Icc 2 N, potentialTerm F T j t y)
  exact ContDiff.sum fun _ hj ↦ smooth_time_potentialTerm (Finset.mem_Icc.mp hj).1 T y

theorem iteratedDeriv_truncW (F : ℝ → ℝ) (N q : ℕ) (T t y : ℝ) :
    iteratedDeriv q (fun s ↦ truncW F N T s y) t =
      ∑ j ∈ Finset.Icc 2 N, iteratedDeriv q (fun s ↦ potentialTerm F T j s y) t := by
  exact iteratedDeriv_fun_sum (f := fun j s ↦ potentialTerm F T j s y)
    (fun _ hj ↦ ((smooth_time_potentialTerm (Finset.mem_Icc.mp hj).1 T y).of_le
      (by simp)).contDiffAt)

private theorem time_bound_of_deriv {g : ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hg : Differentiable ℝ g) (hd : ∀ t, |deriv g t| ≤ B) :
    DerivativeBound (fun t _ ↦ g t) B := by
  refine ⟨hg.continuous.comp continuous_fst, fun _ ↦ hg, fun _ ↦ contDiff_const,
    fun t _ ↦ hd t, ?_, ?_⟩
  · intro t x
    simpa using hB
  · intro t x
    simpa using hB

namespace RealBump

variable (h : RealBump F f c)
include h

theorem potentialTerm_time_majorant (q : ℕ) :
    ∃ M : ℕ → ℝ, Summable M ∧ (∀ j, 0 ≤ M j) ∧ ∀ j : ℕ, 2 ≤ j → ∀ T t y : ℝ,
      |iteratedDeriv q (fun s ↦ potentialTerm F T j s y) t| ≤ M j := by
  obtain ⟨A, hA, ha⟩ := periodic_abs_bound two_pi_pos.ne' (per_periodic F)
    (per_smooth h.support_F h.smooth_F).continuous
  obtain ⟨M, hM, hm⟩ := modeCoeff_deriv_summable (k := 1) zero_lt_one q
  refine ⟨fun j ↦ |M j| * A, hM.abs.mul_right A, fun _ ↦ by positivity, ?_⟩
  intro j hj T t y
  unfold potentialTerm
  rw [iteratedDeriv_mul_const_field, iteratedDeriv_div_const, abs_mul]
  exact mul_le_mul ((hm j hj T t).trans (le_abs_self _)) (ha _) (abs_nonneg _) (abs_nonneg _)

/-- Uniform Cauchy estimate for every fixed time derivative, including order zero. -/
theorem truncW_iteratedDeriv_cauchy (q : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ J : ℕ, ∀ T t y : ℝ, ∀ m ≥ J, ∀ n ≥ J,
      |iteratedDeriv q (fun s ↦ truncW F n T s y) t -
        iteratedDeriv q (fun s ↦ truncW F m T s y) t| ≤ ε := by
  obtain ⟨M, hM, _, hb⟩ := h.potentialTerm_time_majorant q
  obtain ⟨S, hS⟩ := summable_iff_vanishing_norm.mp hM ε hε
  refine ⟨S.sup id, ?_⟩
  intro T t y
  have htail {m n : ℕ} (hm : S.sup id ≤ m) (hmn : m ≤ n) :
      |iteratedDeriv q (fun s ↦ truncW F n T s y) t -
        iteratedDeriv q (fun s ↦ truncW F m T s y) t| ≤ ε := by
    let R := Finset.Icc 2 n \ Finset.Icc 2 m
    have hj : ∀ j ∈ R, 2 ≤ j := fun _ h ↦ (Finset.mem_Icc.mp (Finset.mem_sdiff.mp h).1).1
    have hd : Disjoint R S := by
      refine Finset.disjoint_left.mpr fun j hr hs ↦ (Finset.mem_sdiff.mp hr).2 ?_
      exact Finset.mem_Icc.mpr ⟨hj j hr, (Finset.le_sup (f := id) hs).trans hm⟩
    rw [iteratedDeriv_truncW, iteratedDeriv_truncW,
      ← Finset.sum_sdiff_eq_sub (Finset.Icc_subset_Icc le_rfl hmn)]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply (Finset.sum_le_sum (fun j h ↦ hb j (hj j h) T t y)).trans
    exact (le_abs_self _).trans (hS R hd).le
  intro m hm n hn
  rcases le_total m n with hmn | hnm
  · exact htail hm hmn
  · rw [abs_sub_comm]
    exact htail hn hnm

theorem frozen_time_bounds :
    ∃ B : ℝ, 0 < B ∧ ∀ T y : ℝ, ∀ N : ℕ,
      DerivativeBound (fun t _ ↦ truncW F N T t y) B := by
  obtain ⟨M, hM, hm, hb⟩ := h.potentialTerm_time_majorant 1
  have hp : 0 < 1 + ∑' j, M j := add_pos_of_pos_of_nonneg zero_lt_one (tsum_nonneg hm)
  refine ⟨1 + ∑' j, M j, hp, ?_⟩
  intro T y N
  refine time_bound_of_deriv hp.le ((smooth_time_truncW F N T y).differentiable (by simp)) ?_
  intro t
  rw [← iteratedDeriv_one, iteratedDeriv_truncW]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply (Finset.sum_le_sum (fun j hj ↦ hb j (Finset.mem_Icc.mp hj).1 T t y)).trans
  exact (hM.sum_le_tsum _ (fun j _ ↦ hm j)).trans (le_add_of_nonneg_left zero_le_one)

theorem frozen_time_cauchy {ε : ℝ} (hε : 0 < ε) :
    ∃ J : ℕ, ∀ T y : ℝ, ∀ m ≥ J, ∀ n ≥ J,
      DerivativeBound (fun t _ ↦ truncW F n T t y - truncW F m T t y) ε := by
  obtain ⟨J, hJ⟩ := h.truncW_iteratedDeriv_cauchy 1 hε
  refine ⟨J, ?_⟩
  intro T y m hm n hn
  have hd (N : ℕ) := (smooth_time_truncW F N T y).differentiable (by simp)
  refine time_bound_of_deriv hε.le ((hd n).sub (hd m)) ?_
  intro t
  rw [deriv_fun_sub (hd n t) (hd m t)]
  simpa only [iteratedDeriv_one] using hJ T t y m hm n hn

end RealBump
end GPAM
