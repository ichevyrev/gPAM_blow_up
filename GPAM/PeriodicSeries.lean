module

public import GPAM.MomentCutoff
public import GPAM.EntireKernel
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Smooth spatial periodisation

A quadratic spatial bound suffices at each derivative. For derivatives of
positive order it is uniform in time. The order zero estimate may depend
on the time strip, so summability at one point is used to differentiate.
-/

@[expose] public section
noncomputable section

open Real Set Filter Topology
open scoped ContDiff
namespace GPAM.Moment

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {f : Plane → E} {C R : ℝ}

def orbitSum (f : Plane → E) (p : Plane) :=
  ∑' n : ℤ, f (p + (0,(n:ℝ)*(2*π)))

omit [NormedSpace ℝ E] [CompleteSpace E] in
theorem orbit_periodic (f : Plane → E) (t : ℝ) :
    Function.Periodic (fun x => orbitSum f (t,x)) (2*π) := by
  intro x
  simp only [orbitSum]
  rw [← (Equiv.addRight (1:ℤ)).tsum_eq (fun n : ℤ => f ((t,x) + (0,(n:ℝ)*(2*π))))]
  apply tsum_congr
  intro n
  congr 1
  ext <;> simp [Equiv.addRight]
  ring

private def majorant (C R : ℝ) (n : ℤ) := C * (3+2*R^2) * (1 / (1 + (n:ℝ)^2))

private theorem summable_majorant (C R : ℝ) : Summable (majorant C R) := by
  have ha : Summable (fun n : ℤ => 1 / (1 + (n:ℝ)^2)) := by
    have hs := Real.summable_one_div_int_pow.mpr (by decide : 1 < 2)
    have ht : Summable (fun n : ℤ => if n = 0 then (1:ℝ) else 1 / (n:ℝ)^2) :=
      hs.congr_cofinite (by
        filter_upwards [eventually_cofinite_ne (0:ℤ)] with n hn
        simp [hn])
    refine .of_nonneg_of_le (fun n => by positivity) (fun n => ?_) ht
    split
    · next hn => simp [hn]
    next hn =>
      have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
  exact ha.mul_left _

private theorem majorize {x : ℝ} (hc : 0 ≤ C) (hx : |x| ≤ R) (n : ℤ) :
    C / (1+(x + (n:ℝ)*(2*π))^2) ≤ majorant C R n := by
  have hn : (n:ℝ)^2 ≤ ((n:ℝ)*(2*π))^2 := by
    rw [mul_pow]
    exact le_mul_of_one_le_right (sq_nonneg _)
      (one_le_pow₀ (by linarith [Real.pi_gt_three]))
  have hR : x^2 ≤ R^2 := by nlinarith [sq_abs x,abs_nonneg x]
  have hb : 1+(n:ℝ)^2 ≤ (3+2*R^2)*(1+(x+(n:ℝ)*(2*π))^2) := by
    nlinarith [sq_nonneg (2*x+(n:ℝ)*(2*π)),sq_nonneg (x+(n:ℝ)*(2*π)),
      sq_nonneg (R*(x+(n:ℝ)*(2*π)))]
  rw [majorant,mul_one_div,div_le_div_iff₀ (by positivity) (by positivity),mul_assoc]
  exact mul_le_mul_of_nonneg_left hb hc

structure Decay (f : Plane → E) : Prop where
  smooth : ContDiff ℝ ∞ f
  order_zero : ∀ t, ∃ C : ℝ, 0 < C ∧ ∀ x, ‖f (t,x)‖ ≤ C / (1+x^2)
  positive : ∀ k : ℕ, k ≠ 0 → ∃ C : ℝ, 0 < C ∧ ∀ t x,
    ‖iteratedFDeriv ℝ k f (t,x)‖ ≤ C / (1+x^2)

theorem Decay.summable (h : Decay f) (p : Plane) :
    Summable fun n : ℤ => f (p + (0,(n:ℝ)*(2*π))) := by
  rcases p with ⟨t,x⟩
  obtain ⟨B,hB,hb⟩ := h.order_zero t
  apply Summable.of_norm_bounded (summable_majorant B |x|)
  intro n
  simpa only [Prod.mk_add_mk,add_zero] using
    (hb (x + n*(2*π))).trans (majorize hB.le (le_refl |x|) n)

omit [CompleteSpace E] in
theorem Decay.diff (h : Decay f) : Decay (fderiv ℝ f) := by
  refine ⟨h.smooth.fderiv_right (by simp),fun t => ?_,fun k _ => ?_⟩
  · obtain ⟨B,hB,hb⟩ := h.positive 1 one_ne_zero
    exact ⟨B,hB,fun x => by simpa only [norm_iteratedFDeriv_one] using hb t x⟩
  obtain ⟨B,hB,hb⟩ := h.positive (k+1) (by omega)
  exact ⟨B,hB,fun t x => by rw [norm_iteratedFDeriv_fderiv]; exact hb t x⟩

theorem Decay.orbit_hasFDerivAt (h : Decay f) (p : Plane) :
    HasFDerivAt (orbitSum f) (orbitSum (fderiv ℝ f) p) p := by
  obtain ⟨B,hB,hb⟩ := h.positive 1 one_ne_zero
  let R := |p.2| + 1
  let S : Set Plane := univ ×ˢ Ioo (-R) R
  have hp : p ∈ S := ⟨mem_univ _,abs_lt.mp (lt_add_one _)⟩
  apply hasFDerivAt_tsum_of_isPreconnected (f := fun n : ℤ => fun z : Plane =>
    f (z+(0,(n:ℝ)*(2*π)))) (f' := fun n z => fderiv ℝ f (z+(0,(n:ℝ)*(2*π))))
    (summable_majorant B R) (isOpen_univ.prod isOpen_Ioo)
    (isPreconnected_univ.prod isPreconnected_Ioo) _ _ hp (h.summable p) hp
  · intro n z _
    exact ((h.smooth.differentiable (by simp) _).hasFDerivAt.comp z
      ((hasFDerivAt_id z).add_const (0,(n:ℝ)*(2*π))))
  rintro n ⟨t,x⟩ hz
  have hx : |x| < R := abs_lt.mpr hz.2
  simpa only [Prod.mk_add_mk,add_zero,norm_iteratedFDeriv_one] using
    (hb t (x+n*(2*π))).trans (majorize hB.le hx.le n)

theorem Decay.orbit_fderiv (h : Decay f) :
    fderiv ℝ (orbitSum f) = orbitSum (fderiv ℝ f) :=
  funext fun p => (h.orbit_hasFDerivAt p).fderiv

theorem Decay.orbit_smooth (h : Decay f) : ContDiff ℝ ∞ (orbitSum f) := by
  refine contDiff_infty.mpr fun n => ?_
  induction n generalizing E with
  | zero =>
    rw [Nat.cast_zero,contDiff_zero]
    exact continuous_iff_continuousAt.mpr fun p => (h.orbit_hasFDerivAt p).continuousAt
  | succ n ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv,h.orbit_fderiv]
    exact ⟨fun p => (h.orbit_hasFDerivAt p).differentiableAt,by simp,ih h.diff⟩

omit [NormedSpace ℝ E] [CompleteSpace E] in
private theorem orbit_bound (hc : 0 < C) (h : ∀ t x, ‖f (t,x)‖ ≤ C / (1+x^2)) :
    ∃ B : ℝ, 0 < B ∧ ∀ p : Plane, ‖orbitSum f p‖ ≤ B := by
  let B := ∑' n, majorant C (2*π) n
  refine ⟨max 1 B,lt_of_lt_of_le one_pos (le_max_left ..),?_⟩
  rintro ⟨t,x⟩
  obtain ⟨y,hy,he⟩ := periodic_representative (orbit_periodic f t) x
  change orbitSum f (t,y) = orbitSum f (t,x) at he
  rw [← he]
  apply le_trans _ (le_max_right ..)
  apply tsum_of_norm_bounded (summable_majorant C (2*π)).hasSum
  intro n
  have hy' : |y| ≤ 2*π := (abs_of_nonneg hy.1).trans_le hy.2
  simpa only [Prod.mk_add_mk,add_zero] using
    (h t (y+n*(2*π))).trans (majorize hc.le hy' n)

theorem Decay.orbit_derivative_bound (h : Decay f) (n : ℕ) (hn : n ≠ 0) :
    ∃ B : ℝ, 0 < B ∧ ∀ p, ‖iteratedFDeriv ℝ n (orbitSum f) p‖ ≤ B := by
  induction n generalizing E with
  | zero => contradiction
  | succ n ih =>
    simp_rw [← norm_iteratedFDeriv_fderiv,h.orbit_fderiv]
    by_cases hz : n = 0
    · subst n
      simp only [norm_iteratedFDeriv_zero]
      obtain ⟨B,hB,hb⟩ := h.positive 1 one_ne_zero
      exact orbit_bound hB (fun t x => by simpa only [norm_iteratedFDeriv_one] using hb t x)
    exact ih h.diff hz

end GPAM.Moment
