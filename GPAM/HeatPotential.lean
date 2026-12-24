module

public import GPAM.HeatLayer
public import GPAM.FrozenTime

/-! A concrete scalar heat potential for the smooth truncated data.
The potential is periodic, vanishes in the remote past and solves LQ = ξ. -/

@[expose] public section
noncomputable section

open Real Filter Set Topology
open scoped ContDiff

namespace GPAM

def scalarHeat (u : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  deriv (fun s => u s x) t - deriv (deriv (u t)) x

namespace Heat

def amplitudeW (j : ℕ) (T t : ℝ) : ℝ := modeCoeff 1 j T t / ((2 : ℝ)^j)^2

def component (F : ℝ → ℝ) (T : ℝ) (j : ℕ) := part F (amplitudeW j T) j 0

def remainder (F : ℝ → ℝ) (N : ℕ) (T t x : ℝ) :=
  ∑ j ∈ Finset.Icc 2 N, component F T j t x

theorem control_exists :
    ∃ M : ℕ → ℝ, Summable M ∧ ∀ j : ℕ, 2 ≤ j → ∀ T, Control (amplitudeW j T) (M j) := by
  obtain ⟨A, hA, ha⟩ := modeCoeff_deriv_summable zero_lt_one 0
  obtain ⟨B, hB, hb⟩ := modeCoeff_deriv_summable zero_lt_one 1
  obtain ⟨C, hC, hc⟩ := modeCoeff_deriv_summable zero_lt_one 2
  refine ⟨_, (hA.abs.add hB.abs).add hC.abs, ?_⟩
  intro j hj T
  have hd : HasCompactSupport (amplitudeW j T) := by
    unfold amplitudeW
    simp_rw [div_eq_mul_inv]
    exact (hasCompactSupport_modeCoeff zero_lt_one hj T).mul_right
  refine ⟨(contDiff_modeCoeff zero_lt_one hj T).div_const _, hd, ?_, ?_, ?_⟩
  · intro s
    have h := (ha j hj T s).trans (le_abs_self _)
    rw [iteratedDeriv_zero] at h
    exact h.trans ((le_add_of_nonneg_right (abs_nonneg _)).trans
      (le_add_of_nonneg_right (abs_nonneg _)))
  · intro s
    have h := (hb j hj T s).trans (le_abs_self _)
    have h' := iteratedDeriv_div_const (x := s) (n := 1) (modeCoeff 1 j T) (((2 : ℝ)^j)^2)
    rw [iteratedDeriv_one] at h'
    unfold amplitudeW
    rw [h']
    exact h.trans ((le_add_of_nonneg_left (abs_nonneg _)).trans
      (le_add_of_nonneg_right (abs_nonneg _)))
  · intro s
    have h := (hc j hj T s).trans (le_abs_self _)
    have h' := iteratedDeriv_div_const (x := s) (n := 2) (modeCoeff 1 j T) (((2 : ℝ)^j)^2)
    rw [iteratedDeriv_succ, iteratedDeriv_one] at h'
    unfold amplitudeW
    rw [h']
    exact h.trans (le_add_of_nonneg_left (add_nonneg (abs_nonneg _) (abs_nonneg _)))

variable {F f c : ℝ → ℝ}

theorem component_bounds (h : RealBump F f c) :
    ∃ a : ℕ → ℝ, Summable a ∧ ∀ j : ℕ, 2 ≤ j → ∀ T,
      DerivativeBound (component F T j) (a j) ∧ ∀ t x, |component F T j t x| ≤ a j := by
  obtain ⟨M, hM, hm⟩ := control_exists
  refine ⟨_, hM.mul_right (∑' m, ‖coeff (base F) m‖), ?_⟩
  intro j hj T
  have ha := hm j hj T
  exact ⟨part_bound h ha j, abs_part h ha.zero ha.first j (by decide)⟩

theorem component_periodic (F : ℝ → ℝ) (T : ℝ) (j : ℕ) (t : ℝ) :
    Function.Periodic (component F T j t) (2 * π) := by
  intro x
  apply tsum_congr
  intro m
  have he := (periodic_circleMap 0 1).zsmul (m * (2 : ℤ)^j) (frequency j m * x)
  rw [zsmul_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_ofNat] at he
  unfold term spatial
  rw [mul_add, show direction (frequency j m * x + frequency j m * (2 * π)) =
    direction (frequency j m * x) from he]

theorem component_zero {j : ℕ} {T t : ℝ}
    (ht : ∀ s ≤ t, s ∉ tsupport (modeCoeff 1 j T)) (F : ℝ → ℝ) (x : ℝ) :
    component F T j t x = 0 := by
  have he (s : ℝ) (hs : s ≤ t) : amplitudeW j T =ᶠ[𝓝 s] (fun _ => 0) := by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp (ht s hs)] with u hu
    change modeCoeff 1 j T u = 0 at hu
    simp only [amplitudeW, hu, zero_div]
  have hd (s : ℝ) (hs : s ≤ t) : deriv (amplitudeW j T) s = 0 := by
    rw [(he s hs).deriv_eq, deriv_const']
  have hz : amplitudeW j T t = 0 := (he t le_rfl).eq_of_nhds
  simp [component, part, term, adjustment, hz, decayResponse_eq_zero_of_past _ hd]

theorem heat_remainder (h : RealBump F f c) (N : ℕ) (T t x : ℝ) :
    scalarHeat (remainder F N T) t x = -deriv (fun s => truncW F N T s x) t := by
  obtain ⟨_, _, hm⟩ := control_exists
  have ha (j : ℕ) (hj : j ∈ Finset.Icc 2 N) := hm j (Finset.mem_Icc.mp hj).1 T
  have hs (l : ℕ) (hl : l+1 ≤ 2) (y : ℝ) := HasDerivAt.fun_sum (u := Finset.Icc 2 N)
    (fun j hj => part_space h (ha j hj) j hl t y)
  have he : deriv (remainder F N T t) =
      fun y => ∑ j ∈ Finset.Icc 2 N, part F (amplitudeW j T) j 1 t y :=
    funext fun y => (hs 0 (by decide) y).deriv
  rw [scalarHeat, he, (hs 1 (by decide) x).deriv]
  unfold remainder component
  rw [deriv_fun_sum (fun j hj => (part_time h (ha j hj) j t x).differentiableAt),
    ← Finset.sum_sub_distrib, ← iteratedDeriv_one (f := fun s => truncW F N T s x), iteratedDeriv_truncW, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hi := part_heat h (ha j hj) j t x
  rw [show deriv (part F (amplitudeW j T) j 0 t) = part F (amplitudeW j T) j 1 t from
    funext fun y => (part_space h (ha j hj) j (by decide : 0+1 ≤ 2) t y).deriv,
    (part_space h (ha j hj) j (by decide : 1+1 ≤ 2) t x).deriv, neg_mul] at hi
  rw [iteratedDeriv_one, show (fun s => potentialTerm F T j s x) =
    (fun s => amplitudeW j T s * per F (2^j * x)) from rfl, deriv_mul_const_field]
  exact hi

end Heat
end GPAM
