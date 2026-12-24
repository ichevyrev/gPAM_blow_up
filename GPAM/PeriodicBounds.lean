module

public import GPAM.PeriodicSeries
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # Global control of ordered partial derivatives after periodisation -/

@[expose] public section
noncomputable section

open Real Set
open scoped ContDiff
namespace GPAM.Six
open Negative

def Axis.vector : Axis → Point
  | .time => (1,0)
  | .space => (0,1)

theorem mixed_step {f : Field} (hf : ContDiff ℝ ∞ f.uncurry) (i : Axis) :
    (mixed [i] f).uncurry = fun p => fderiv ℝ f.uncurry p i.vector := by
  funext p
  have hd := (hf.differentiable (by simp) p).hasFDerivAt
  cases i with
  | time =>
    have he : HasDerivAt (fun t => (t,p.2)) (1,0) p.1 :=
      (hasDerivAt_id' p.1).prodMk (hasDerivAt_const _ p.2)
    exact (hd.comp_hasDerivAt p.1 he).deriv
  | space =>
    have he : HasDerivAt (fun x => (p.1,x)) (0,1) p.2 :=
      (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2)
    exact (hd.comp_hasDerivAt p.2 he).deriv

theorem mixed_control {f : Field} (hf : ContDiff ℝ ∞ f.uncurry) (q : List Axis) :
    ContDiff ℝ ∞ (mixed q f).uncurry ∧
    ∀ n : ℕ, ∀ p : Point, ‖iteratedFDeriv ℝ n (mixed q f).uncurry p‖ ≤
      ‖iteratedFDeriv ℝ (n + q.length) f.uncurry p‖ := by
  induction q with
  | nil => exact ⟨hf,fun _ _ => le_rfl⟩
  | cons i q ih =>
    rw [show i::q = [i] ++ q from rfl, mixed_append,mixed_step ih.1]
    have hc : ContDiff ℝ ∞ (fderiv ℝ (mixed q f).uncurry) := ih.1.fderiv_right (by simp)
    refine ⟨hc.clm_apply contDiff_const, fun n p => ?_⟩
    have hu : ‖i.vector‖ = 1 := by cases i <;> simp [Axis.vector,Prod.norm_def]
    refine (norm_iteratedFDeriv_clm_apply_const (c := i.vector) hc.contDiffAt
      (by simp : (n : WithTop ℕ∞) ≤ ∞)).trans ?_
    rw [hu,one_mul,norm_iteratedFDeriv_fderiv]
    rw [show n + ([i] ++ q).length = n+1+q.length by simp; omega]
    exact ih.2 (n+1) p

theorem boundedPartials_of_derivatives {f : Field} (hf : ContDiff ℝ ∞ f.uncurry)
    (hb : ∀ n : ℕ, ∃ B : ℝ, 0 < B ∧ ∀ p, ‖iteratedFDeriv ℝ n f.uncurry p‖ ≤ B) :
    BoundedPartials f := by
  intro q
  obtain ⟨B,hB,h⟩ := hb q.length
  refine ⟨B,hB,fun t x => ?_⟩
  have he := (mixed_control hf q).2 0 (t,x)
  rw [norm_iteratedFDeriv_zero,zero_add] at he
  exact he.trans (h _)

end GPAM.Six
