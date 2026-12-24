module

public import GPAM.MomentDyadic

/-! # All mixed derivative estimates for the kernel pieces

A word of time and space directions encodes any ordered partial derivative.
The degree of a time direction is two and that of a space direction is one.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Real Set Topology
open scoped ContDiff

namespace GPAM.Moment

inductive Axis where
  | time
  | space

def Axis.vector : Axis → Plane
  | .time => (1,0)
  | .space => (0,1)

def Axis.degree : Axis → ℕ
  | .time => 2
  | .space => 1

def weight : List Axis → ℕ
  | [] => 0
  | a :: as => a.degree + weight as

def mixed (g : Plane → ℝ) : List Axis → Plane → ℝ
  | [] => g
  | a :: as => fun p => fderiv ℝ (mixed g as) p a.vector

variable {χ g : Plane → ℝ}

theorem mixed_smooth (hg : ContDiff ℝ ∞ g) (as : List Axis) : ContDiff ℝ ∞ (mixed g as) := by
  induction as with
  | nil => exact hg
  | cons a as ih => exact (ih.fderiv_right (by simp)).clm_apply contDiff_const

theorem mixed_compact (hg : HasCompactSupport g) (as : List Axis) :
    HasCompactSupport (mixed g as) := by
  induction as with
  | nil => exact hg
  | cons a as ih => exact ih.fderiv_apply ℝ a.vector

private def linearScale (j : ℕ) : Plane →L[ℝ] Plane :=
  ((4:ℝ)^j • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    ((2:ℝ)^j • ContinuousLinearMap.snd ℝ ℝ ℝ)

private theorem scale_axis (j : ℕ) (a : Axis) :
    linearScale j a.vector = ((2:ℝ)^j)^a.degree • a.vector := by
  change scale j a.vector = _
  cases a <;> ext <;> simp [scale,Axis.vector,Axis.degree]
  rw [←pow_mul,mul_comm,pow_mul]
  norm_num

theorem Cutoff.mixed_scale (h : Cutoff χ) (j : ℕ) (as : List Axis) (p : Plane) :
    mixed (piece χ j) as p =
      ((2:ℝ)^j)^(1+weight as) * mixed (piece χ 0) as (scale j p) := by
  induction as generalizing p with
  | nil => simpa [weight,mixed] using piece_scale χ j p
  | cons a as ih =>
    let F := mixed (piece χ 0) as
    have hg : Differentiable ℝ F := (mixed_smooth (h.piece_smooth 0) as).differentiable (by simp)
    let c := ((2:ℝ)^j)^(1+weight as)
    have hh : mixed (piece χ j) as = fun p => c * F (linearScale j p) := funext ih
    have hd := (((hg (linearScale j p)).hasFDerivAt.comp p
      (linearScale j).hasFDerivAt).const_mul c).fderiv
    simp only [Function.comp_apply] at hd
    simp only [mixed,hh,hd]
    rw [smul_apply,ContinuousLinearMap.comp_apply,
      scale_axis,map_smul, smul_eq_mul,smul_eq_mul,weight]
    change c * (_ * fderiv ℝ F (scale j p) a.vector) = _ * fderiv ℝ F (scale j p) a.vector
    unfold c
    rw [←mul_assoc, ←pow_add]
    congr 2
    omega

theorem Cutoff.derivative_estimate (h : Cutoff χ) (as : List Axis) :
    ∃ B : ℝ, 0 < B ∧ ∀ j p, |mixed (piece χ j) as p| ≤ B * (2:ℝ)^(j*(1+weight as)) := by
  obtain ⟨B,hB⟩ := (mixed_compact (h.piece_compact 0) as).exists_bound_of_continuous
    (mixed_smooth (h.piece_smooth 0) as).continuous
  refine ⟨max 1 B,lt_of_lt_of_le zero_lt_one (le_max_left ..),fun j p => ?_⟩
  rw [h.mixed_scale,abs_mul,abs_of_pos (by positivity : 0 < ((2:ℝ)^j)^(1+weight as)),
    pow_mul,mul_comm (max 1 B)]
  exact mul_le_mul_of_nonneg_left ((hB _).trans (le_max_right ..)) (by positivity)

end GPAM.Moment
