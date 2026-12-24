module

public import GPAM.Layer
public import GPAM.Time
import Mathlib.Tactic.Module

/-! The series (7), with the time convolution taken on each Fourier mode. -/

@[expose] public section
noncomputable section

open Real Filter Topology Set
namespace GPAM

def finiteCorrection (f : ℝ → ℝ) (N : ℕ) (T t x : ℝ) : ℂ :=
  ∑ j ∈ Finset.Icc 2 N, layer f (modeCoeff 2 j T) j 0 t x

/-- The locally finite sum at a time t strictly before explosion. -/
def correction (f : ℝ → ℝ) (T t : ℝ) : ℝ → ℂ :=
  finiteCorrection f ⌈logRadius T t⌉₊ T t

def profile (f : ℝ → ℝ) (T t x : ℝ) : ℂ :=
  radial T t x + correction f T t x

theorem logRadius_mono {T t s : ℝ} (ht : t < T) (hs : s ≤ t) :
    logRadius T s ≤ logRadius T t := by
  rw [logRadius_eq, logRadius_eq]
  exact div_le_div_of_nonneg_right
    (by simpa only [one_div] using
      one_div_le_one_div_of_le (sub_pos.mpr ht) (sub_le_sub_left hs T))
    (log_nonneg (by norm_num))

theorem correction_eq {T t : ℝ} (ht : t < T) {N : ℕ} (hN : logRadius T t ≤ N)
    (f : ℝ → ℝ) : correction f T t = finiteCorrection f N T t := by
  funext x
  apply Finset.sum_subset (Finset.Icc_subset_Icc le_rfl (Nat.ceil_le.mpr hN))
  intro j hj hj'
  have hjn : ⌈logRadius T t⌉₊ < j :=
    lt_of_not_ge (fun h => hj' (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, h⟩))
  apply layer_zero_past
  intro s hs
  have hw := weight_eq_zero_of_lt ((logRadius_mono ht hs).trans (Nat.le_ceil _)) hjn
  rw [modeCoeff_of_lt _ _ (hs.trans_lt ht)]
  change amplitude T s * weight j (logRadius T s) ^ 2 = 0
  rw [hw, zero_pow (by decide : 2 ≠ 0), mul_zero]

theorem correction_local {T t : ℝ} (ht : t < T) (f : ℝ → ℝ) :
    ∃ N : ℕ, logRadius T t ≤ N ∧
      correction f T =ᶠ[𝓝 t] finiteCorrection f N T := by
  obtain ⟨s, hs, hs'⟩ := exists_between ht
  obtain ⟨N, hN⟩ := past_cutoff hs'
  refine ⟨N, hN t hs.le, ?_⟩
  filter_upwards [gt_mem_nhds hs] with v hv
  exact correction_eq (hv.trans hs') (hN v hv.le) f

theorem correction_periodic (f : ℝ → ℝ) (T t : ℝ) :
    Function.Periodic (correction f T t) (2 * π) := by
  intro x
  unfold correction finiteCorrection
  exact Finset.sum_congr rfl fun j _ => layer_periodic _ _ _ _ _ x

theorem profile_periodic (f : ℝ → ℝ) (T t : ℝ) :
    Function.Periodic (profile f T t) (2 * π) := by
  intro x
  simp only [profile, radial, correction_periodic f T t x, direction, periodic_circleMap 0 1 x]

variable {F f c : ℝ → ℝ} {T t : ℝ}

theorem correction_bounded (h : RealBump F f c) :
    ∃ C : ℝ, ∀ T t x, ‖correction f T t x‖ ≤ C := by
  obtain ⟨M, hM, hle⟩ := modeCoeff_deriv_summable (by decide : 0 < 2) 0
  simp only [iteratedDeriv_zero] at hle
  let S := ∑' m : ℤ, ‖coeff (shape f) m‖
  have hS : 0 ≤ S := tsum_nonneg fun _ => norm_nonneg _
  have hs := (hM.abs.mul_left 4).mul_right S
  refine ⟨∑' j, 4 * |M j| * S, fun T t x => ?_⟩
  unfold correction finiteCorrection
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum ?_).trans
    (hs.sum_le_tsum _ (fun j _ => by positivity)))
  intro j hj
  have hj' := (Finset.mem_Icc.mp hj).1
  have ha (s : ℝ) :
      |modeCoeff 2 j T s| ≤ |M j| * ((2 : ℝ)^j)^2 := by
    have hh := (hle j hj' T s).trans (le_abs_self _)
    rwa [abs_div, abs_of_pos (by positivity : 0 < ((2 : ℝ)^j)^2),
      div_le_iff₀ (by positivity : 0 < ((2 : ℝ)^j)^2)] at hh
  simpa only [mul_div_cancel_right₀ _ (by positivity : ((2 : ℝ)^j)^2 ≠ 0),
    pow_zero, mul_one, one_mul, S] using layer_estimate h hj' ha 0 t x

theorem correction_differentiable (h : RealBump F f c) (ht : t < T) (x : ℝ) :
    DifferentiableAt ℝ (fun s => correction f T s x) t ∧
    Differentiable ℝ (correction f T t) ∧ Differentiable ℝ (deriv (correction f T t)) := by
  obtain ⟨N, _, he⟩ := correction_local ht f
  have hs (j : ℕ) (hj : j ∈ Finset.Icc 2 N) := contDiff_modeCoeff
    (by decide : 0 < 2) (Finset.mem_Icc.mp hj).1 T
  have hc (j : ℕ) (hj : j ∈ Finset.Icc 2 N) := hasCompactSupport_modeCoeff
    (by decide : 0 < 2) (Finset.mem_Icc.mp hj).1 T
  constructor
  · have H := HasDerivAt.fun_sum (u := Finset.Icc 2 N) (fun j hj =>
      layer_time h (Finset.mem_Icc.mp hj).1 (hs j hj) (hc j hj) 0 t x)
    exact H.differentiableAt.congr_of_eventuallyEq (he.mono fun s h' => congrFun h' x)
  rw [he.eq_of_nhds]
  have H (k : ℕ) (y : ℝ) := HasDerivAt.fun_sum (u := Finset.Icc 2 N)
    (fun j hj => layer_space h (Finset.mem_Icc.mp hj).1
      (hs j hj).continuous (hc j hj) k t y)
  refine ⟨fun y => (H 0 y).differentiableAt, ?_⟩
  rw [show deriv (finiteCorrection f N T t) =
        fun y => ∑ j ∈ Finset.Icc 2 N, layer f (modeCoeff 2 j T) j 1 t y
      from funext fun y => (H 0 y).deriv]
  exact fun y => (H 1 y).differentiableAt

theorem heat_correction_sum (h : RealBump F f c) (ht : t < T) (x : ℝ) :
    ∃ N : ℕ, logRadius T t ≤ N ∧
    heat (correction f T) t x = ∑ j ∈ Finset.Icc 2 N, modeCoeff 2 j T t •
      ((per f (2 ^ j * x) ^ 2 - 1 : ℝ) • direction x) := by
  obtain ⟨N, hN, he⟩ := correction_local ht f
  refine ⟨N, hN, ?_⟩
  have hs (j : ℕ) (hj : j ∈ Finset.Icc 2 N) := contDiff_modeCoeff
    (by decide : 0 < 2) (Finset.mem_Icc.mp hj).1 T
  have hc (j : ℕ) (hj : j ∈ Finset.Icc 2 N) := hasCompactSupport_modeCoeff
    (by decide : 0 < 2) (Finset.mem_Icc.mp hj).1 T
  have H (k : ℕ) (y : ℝ) := HasDerivAt.fun_sum (u := Finset.Icc 2 N)
    (fun j hj => layer_space h (Finset.mem_Icc.mp hj).1
      (hs j hj).continuous (hc j hj) k t y)
  have he' : (fun s => correction f T s x) =ᶠ[𝓝 t] fun s => finiteCorrection f N T s x :=
    he.mono fun s h' => congrFun h' x
  rw [heat, he'.deriv_eq, he.eq_of_nhds,
    show deriv (finiteCorrection f N T t) =
        fun y => ∑ j ∈ Finset.Icc 2 N, layer f (modeCoeff 2 j T) j 1 t y
      from funext fun y => (H 0 y).deriv, (H 1 x).deriv]
  unfold finiteCorrection
  rw [deriv_fun_sum (fun j hj => (layer_time h (Finset.mem_Icc.mp hj).1 (hs j hj)
    (hc j hj) 0 t x).differentiableAt), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hd (k : ℕ) (y : ℝ) := layer_space h (Finset.mem_Icc.mp hj).1
    (hs j hj).continuous (hc j hj) k t y
  have hh := heat_layer h (Finset.mem_Icc.mp hj).1 (hs j hj) (hc j hj) t x
  rw [heat, show deriv (layer f (modeCoeff 2 j T) j 0 t) =
    layer f (modeCoeff 2 j T) j 1 t from funext fun y => (hd 0 y).deriv,
    (hd 1 x).deriv] at hh
  exact hh

theorem heat_correction (h : RealBump F f c) (ht : t < T) (hr : 4 ≤ radius T t) (x : ℝ) :
    heat (correction f T) t x =
      (amplitude T t * (oscillation f T t x ^ 2 - 1)) • direction x := by
  obtain ⟨N, hN, he⟩ := heat_correction_sum h ht x
  rw [he, oscillation_eq hN, h.wave_sq]
  simp_rw [modeCoeff_of_lt _ _ ht, smul_smul]
  rw [← Finset.sum_smul]
  congr 1
  have hn := sum_weight_sq (logRadius_ge_two hr) hN
  unfold waves per
  simp_rw [mul_assoc, mul_sub, mul_one]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  unfold logRadius at hn ⊢
  rw [hn, mul_one]

theorem heat_profile (h : RealBump F f c) (ht : t < T) (hr : 4 ≤ radius T t) (x : ℝ) :
    heat (profile f T) t x = (amplitude T t * oscillation f T t x ^ 2) • direction x := by
  obtain ⟨hd, hx, hxx⟩ := correction_differentiable h ht x
  have ha : heat (profile f T) t x =
      heat (radial T) t x + heat (correction f T) t x := by
    have hs : deriv (profile f T t) =
        fun y => deriv (radial T t) y + deriv (correction f T t) y :=
      funext fun y => ((radial_space T t y).differentiableAt.hasDerivAt.fun_add
        (hx y).hasDerivAt).deriv
    rw [heat, hs, deriv_fun_add (radial_second T t x).differentiableAt (hxx x)]
    unfold profile
    rw [deriv_fun_add (radial_time ht x).differentiableAt hd]
    unfold heat
    abel
  rw [ha, heat_radial ht, heat_correction h ht hr, ← add_smul]
  congr 1
  ring

end GPAM
