module

public import GPAM.HeatPotential
public import GPAM.UniformDeriv
public import GPAM.LevelBounds

/-! The derivative estimates for the heat potential require no bounds
on the spatial derivatives of the limiting spatial potential. -/

@[expose] public section
noncomputable section

open Real Filter Set Topology
open scoped ContDiff

namespace GPAM

def heatPotential (F : ℝ → ℝ) (N : ℕ) (T : ℝ) : ℝ → ℝ → ℝ :=
  truncPotential F N T + Heat.remainder F N T

theorem heatPotential_periodic (F : ℝ → ℝ) (N : ℕ) (T t : ℝ) :
    Function.Periodic (heatPotential F N T t) (2 * π) := by
  intro x
  simp only [heatPotential, Pi.add_apply, truncPotential_periodic F N T t x, Heat.remainder]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun j _ => Heat.component_periodic F T j t x)

variable {F f c : ℝ → ℝ} {T p : ℝ}

namespace Heat

theorem remainder_bounds (h : RealBump F f c) :
    ∃ B : ℝ, 0 < B ∧ ∀ T N, DerivativeBound (remainder F N T) B ∧
      ∀ t x, |remainder F N T t x| ≤ B := by
  obtain ⟨a, ha, hb⟩ := component_bounds h
  obtain ⟨B,hB,hb'⟩ := DerivativeBound.truncation_bounds_uniform ha
  refine ⟨max B (∑' j, |a j|), hB.trans_le (le_max_left ..), fun T N =>
    ⟨(hb' (u := component F T) (fun j hj => (hb j hj T).1) N).mono (le_max_left ..), ?_⟩⟩
  intro t x
  apply le_trans _ (le_max_right ..)
  refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum ?_).trans
    (ha.abs.sum_le_tsum _ (fun j _ => abs_nonneg (a j))))
  exact fun j hj => ((hb j (Finset.mem_Icc.mp hj).1 T).2 t x).trans (le_abs_self _)

theorem remainder_cauchy (h : RealBump F f c) {ε : ℝ} (hε : 0 < ε) :
    ∃ J : ℕ, ∀ T, ∀ m ≥ J, ∀ n ≥ J,
      DerivativeBound (remainder F n T - remainder F m T) ε ∧
      ∀ t x, |remainder F n T t x - remainder F m T t x| ≤ ε := by
  obtain ⟨a, ha, hb⟩ := component_bounds h
  obtain ⟨I,hI⟩ := DerivativeBound.truncation_cauchy_uniform ha hε
  obtain ⟨S,hS⟩ := summable_iff_vanishing_norm.mp ha.abs ε hε
  refine ⟨max I (S.sup id), ?_⟩
  intro T m hm n hn
  refine ⟨hI (u := component F T) (fun j hj => (hb j hj T).1) n
    (le_trans (le_max_left ..) hn) m (le_trans (le_max_left ..) hm), ?_⟩
  intro t x
  have he {u v : ℕ} (hu : max I (S.sup id) ≤ u) (huv : u ≤ v) :
      |remainder F v T t x - remainder F u T t x| ≤ ε := by
    let R := Finset.Icc 2 v \ Finset.Icc 2 u
    have hd : Disjoint R S := by
      refine Finset.disjoint_left.mpr fun j hj hj' => (Finset.mem_sdiff.mp hj).2 ?_
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_sdiff.mp hj).1).1,
        (Finset.le_sup (f := id) hj').trans ((le_max_right ..).trans hu)⟩
    rw [remainder, remainder, ← Finset.sum_sdiff_eq_sub (Finset.Icc_subset_Icc le_rfl huv)]
    refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum ?_).trans
      ((le_abs_self _).trans (hS R hd).le))
    exact fun j hj => ((hb j (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hj).1).1 T).2 t x).trans
      (le_abs_self _)
  rcases le_total m n with hmn | hnm
  · exact he hm hmn
  rw [abs_sub_comm]
  exact he hn hnm

end Heat

namespace RealBump

variable (h : RealBump F f c)
include h

theorem heatPotential_eq (N : ℕ) (T t x : ℝ) :
    scalarHeat (heatPotential F N T) t x = truncNoise f N T t x := by
  obtain ⟨_, _, hb⟩ := Heat.remainder_bounds h
  have hy := (hb T N).1
  have ht := ((smooth_time_truncW F N T x).differentiable (by simp)) t
  have hw : ContDiff ℝ 2 (truncPotential F N T t) :=
    ((h.smooth_truncPotential N T).of_le (by simp)).comp (contDiff_const.prodMk contDiff_id)
  have he : deriv (heatPotential F N T t) =
      fun y => deriv (truncPotential F N T t) y + deriv (Heat.remainder F N T t) y :=
    funext fun y => ((hw.differentiable (by simp) y).hasDerivAt.fun_add
      (((hy.space t).differentiable (by simp) y).hasDerivAt)).deriv
  have hd {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u) : Differentiable ℝ (deriv u) :=
    (hu.of_le (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).deriv'.differentiable_one
  rw [scalarHeat, he, deriv_fun_add (hd hw x) (hd (hy.space t) x), h.truncNoise_eq]
  have hi := Heat.heat_remainder h N T t x
  rw [scalarHeat] at hi
  change deriv (fun s => truncW F N T s x + Heat.remainder F N T s x) t - _ = _
  rw [deriv_fun_add ht (hy.time x t)]
  linarith

theorem heatPotential_bounds :
    ∃ B : ℝ, 0 < B ∧ ∀ T N, DerivativeBound (heatPotential F N T - truncPotential F N T) B ∧
      ∀ t x, |heatPotential F N T t x - truncPotential F N T t x| ≤ B := by
  simpa only [heatPotential, add_sub_cancel_left, Pi.add_apply] using Heat.remainder_bounds h

theorem heatPotential_cauchy {ε : ℝ} (hε : 0 < ε) :
    ∃ J : ℕ, ∀ T, ∀ m ≥ J, ∀ n ≥ J,
      DerivativeBound ((heatPotential F n T - truncPotential F n T) -
        (heatPotential F m T - truncPotential F m T)) ε ∧
      ∀ t x, |(heatPotential F n T t x - truncPotential F n T t x) -
        (heatPotential F m T t x - truncPotential F m T t x)| ≤ ε := by
  simpa only [heatPotential, add_sub_cancel_left, Pi.add_apply] using Heat.remainder_cauchy h hε

theorem heat_second_bound (hp : 1 < p) (hp' : p < 4 / 3) :
    ∃ C : ℝ, 0 < C ∧ ∀ T N,
      CenteredBound (secondLevel f c N T (heatPotential F N T)) (2 - 2 * p) C := by
  obtain ⟨_, hB, hb⟩ := h.heatPotential_bounds
  obtain ⟨C, hC, hc⟩ := h.secondLevel_bounds hp hp' hB
  exact ⟨C, hC, fun T N => hc T N _ (hb T N).1⟩

end RealBump
end GPAM
