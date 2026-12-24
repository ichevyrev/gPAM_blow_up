module

public import GPAM.Joint
public import GPAM.Dyadic

/-! Regularity of the correction on the entire open half-cylinder. -/

@[expose] public section
noncomputable section

open Real Filter Set Topology
open scoped ContDiff
namespace GPAM

variable {F f c : ℝ → ℝ} {T t : ℝ}

theorem correction_local_sum (f : ℝ → ℝ) (ht : t < T) {N : ℕ}
    (hN : logRadius T t < (N : ℝ)) (x : ℝ) :
    Function.uncurry (correction f T) =ᶠ[𝓝 (t,x)]
      fun z => ∑ j ∈ Finset.Icc 2 N, jointLayer f (modeCoeff 2 j T) j 0 z := by
  have he : ContinuousAt (fun z : ℝ × ℝ => logRadius T z.1) (t,x) := by
    simp_rw [logRadius_eq]
    have hn : T - (t,x).1 ≠ 0 := (sub_pos.mpr ht).ne'
    fun_prop (disch := assumption)
  filter_upwards [continuousAt_fst.eventually (gt_mem_nhds ht), he.eventually
    (gt_mem_nhds hN)] with z hz hz'
  exact congrFun (correction_eq hz (le_of_lt hz') f) z.2

private theorem layer_smooth (h : RealBump F f c) {j : ℕ} (hj : 2 ≤ j) (T : ℝ) :
    ContDiff ℝ ∞ (jointLayer f (modeCoeff 2 j T) j 0) :=
  contDiff_jointLayer h hj (contDiff_modeCoeff (by decide) hj T)
    (hasCompactSupport_modeCoeff (by decide) hj T) 0

theorem correction_smooth (h : RealBump F f c) (ht : t < T) (x : ℝ) :
    ContDiffAt ℝ ∞ (Function.uncurry (correction f T)) (t,x) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (logRadius T t)
  refine ContDiffAt.congr_of_eventuallyEq ?_ (correction_local_sum f ht hN x)
  exact (ContDiff.sum fun j hj => layer_smooth h (Finset.mem_Icc.mp hj).1 T).contDiffAt

theorem profile_smooth (h : RealBump F f c) (ht : t < T) (x : ℝ) :
    ContDiffAt ℝ ∞ (Function.uncurry (profile f T)) (t,x) := by
  refine ContDiffAt.add (f := Function.uncurry (radial T)) ?_ (correction_smooth h ht x)
  have hn : T - (t,x).1 ≠ 0 := (sub_pos.mpr ht).ne'
  change ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => radius T z.1 • direction z.2) (t,x)
  unfold direction circleMap radius
  have hd : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => (z.2 : ℂ)) (t,x) :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp (t,x) contDiffAt_snd
  fun_prop (disch := assumption)

theorem profile_smooth_space (h : RealBump F f c) (ht : t < T) :
    ContDiff ℝ ∞ (profile f T t) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  exact (profile_smooth h ht x).comp x (contDiffAt_const.prodMk contDiffAt_id)

theorem correction_derivatives (h : RealBump F f c) (n : ℕ) (hn : 1 ≤ n) :
    ∃ B : ℝ, 0 < B ∧ ∀ T t : ℝ, t < T → 4 < radius T t → ∀ x : ℝ,
      ‖iteratedFDeriv ℝ n (Function.uncurry (correction f T)) (t,x)‖ ≤
        B * radius T t ^ (n - 1) * (1 + log (radius T t)) ^ (2*n+3) := by
  obtain ⟨C, hC, hc⟩ := jointLayer_bound h n 0 0
  simp only [iteratedDeriv_zero, zero_add] at hc
  obtain ⟨D, hD, hd⟩ := dyadic_derivative_sum n hn
  refine ⟨C * D, mul_pos hC hD, fun T t ht hr x => ?_⟩
  obtain ⟨N, hN, hs⟩ := hd T t ht hr
  rw [((correction_local_sum f ht hN x).iteratedFDeriv ℝ n).eq_of_nhds,
      iteratedFDeriv_fun_sum_apply (fun j hj =>
        (contDiff_infty.mp (layer_smooth h (Finset.mem_Icc.mp hj).1 T) n).contDiffAt)]
  refine (norm_sum_le ..).trans ((Finset.sum_le_sum
    (fun j hj => hc j (Finset.mem_Icc.mp hj).1 T (t,x))).trans ?_)
  rw [← Finset.mul_sum, mul_assoc C, mul_assoc C]
  exact mul_le_mul_of_nonneg_left hs hC.le

end GPAM
