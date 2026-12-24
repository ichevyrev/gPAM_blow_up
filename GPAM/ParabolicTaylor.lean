module

public import GPAM.Holder
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Smooth fields on a compact parabolic cylinder

We use the same estimates for scalar heat potentials and vector-valued
coefficients. The only first-order Taylor term of parabolic degree below
two is the spatial derivative. A time increment is already quadratic in
the parabolic distance.
-/

public section

open Set Real
open scoped ContDiff

namespace GPAM

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℝ → ℝ → E} {T : ℝ} (hu : ContDiffOn ℝ ∞ u.uncurry {p | p.1 < T})

include hu

private theorem space_hasDeriv {s : ℝ} (hs : s < T) (y : ℝ) :
    HasDerivAt (u s) (fderiv ℝ u.uncurry (s, y) (0, 1)) y := by
  have ho : IsOpen {p : ℝ × ℝ | p.1 < T} := isOpen_lt continuous_fst continuous_const
  have h := (hu.contDiffAt (ho.mem_nhds (x := (s,y)) hs)).differentiableAt (by simp)
  exact h.hasFDerivAt.comp_hasDerivAt y ((hasDerivAt_const y s).prodMk (hasDerivAt_id' y))

theorem smooth_parabolic_space :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => deriv (u p.1) p.2) {p | p.1 < T} := by
  have ho : IsOpen {p : ℝ × ℝ | p.1 < T} := isOpen_lt continuous_fst continuous_const
  have hc := (contDiffOn_infty_iff_fderiv_of_isOpen ho).mp hu
  exact (hc.2.clm_apply (contDiffOn_const (c := (0, 1)))).congr fun p hp =>
    (space_hasDeriv hu hp p.2).deriv

section Closed

variable {S R : ℝ} (hc : ContDiffOn ℝ ∞ u.uncurry {p | p.1 ∈ Icc 0 S})
omit hu
include hc

theorem closed_parabolic_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc 0 S, ∀ x ∈ Icc (-R) R, ‖u t x‖ ≤ C := by
  have hk : IsCompact (Icc 0 S ×ˢ Icc (-R) R) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn
    (hc.continuousOn.mono fun _ hz => hz.1)
  exact ⟨max 1 B, lt_max_of_lt_left zero_lt_one, fun t ht x hx =>
    (hB (t,x) ⟨ht,hx⟩).trans (le_max_right _ _)⟩

private theorem smooth_rectangle_lip :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc 0 S, ∀ x ∈ Icc (-R) R, ∀ s ∈ Icc 0 S, ∀ y ∈ Icc (-R) R,
      ‖u t x - u s y‖ ≤ C * max |t-s| |x-y| := by
  have hv : Convex ℝ (Icc 0 S ×ˢ Icc (-R) R) := (convex_Icc ..).prod (convex_Icc ..)
  have hk : IsCompact (Icc 0 S ×ˢ Icc (-R) R) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨B,hB⟩ := (hc.mono fun _ hz => hz.1).exists_lipschitzOnWith
    (by simp) hv hk
  refine ⟨B+1, by positivity, fun t ht x hx s hs y hy => ?_⟩
  have h := hB.dist_le_mul (t,x) ⟨ht,hx⟩ (s,y) ⟨hs,hy⟩
  rw [dist_eq_norm, Prod.dist_eq, Real.dist_eq, Real.dist_eq] at h
  exact h.trans (mul_le_mul_of_nonneg_right (lt_add_one _).le (by positivity))

omit hc in
private theorem time_le_parabolic_sq (t x s y : ℝ) : |t-s| ≤ parabolicDist t x s y ^ 2 := by
  calc
    |t-s| = (√|t-s|)^2 := (sq_sqrt (abs_nonneg _)).symm
    _ ≤ _ := pow_le_pow_left₀ (sqrt_nonneg _) (le_add_of_nonneg_right (abs_nonneg _)) _

theorem closed_parabolic_lip :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc 0 S, ∀ x ∈ Icc (-R) R, ∀ s ∈ Icc 0 S, ∀ y ∈ Icc (-R) R,
      parabolicDist t x s y ≤ 1 → ‖u t x - u s y‖ ≤ C * parabolicDist t x s y := by
  obtain ⟨C,hC,h⟩ := smooth_rectangle_lip (R := R) hc
  refine ⟨C,hC,fun t ht x hx s hs y hy hd => (h t ht x hx s hs y hy).trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ hC.le
  refine max_le ((time_le_parabolic_sq t x s y).trans ?_) (le_add_of_nonneg_left (sqrt_nonneg _))
  rw [sq]
  exact mul_le_of_le_one_left (parabolicDist_nonneg ..) hd

/-- The spatial Taylor remainder is bounded by the Lipschitz constant of
the spatial derivative times the square of the spatial increment. -/
private theorem space_remainder {B s x y : ℝ}
    (hB : 0 < B) (hs : s ∈ Icc 0 S) (hx : x ∈ Icc (-R) R) (hy : y ∈ Icc (-R) R)
    (hl : ∀ z ∈ Icc (-R) R, ‖deriv (u s) z - deriv (u s) y‖ ≤ B * |z-y|) :
    ‖u s x - u s y - (x-y) • deriv (u s) y‖ ≤ B * |x-y| ^ 2 := by
  let v (z : ℝ) := u s z - z • deriv (u s) y
  have hv (z : ℝ) : HasDerivAt v (deriv (u s) z - deriv (u s) y) z := by
    have hs' : ContDiff ℝ ∞ (u s) :=
      hc.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun _ => hs)
    have hu' := (hs'.differentiable (by simp) z).hasDerivAt
    simpa only [one_smul, v, Pi.sub_def] using hu'.sub ((hasDerivAt_id' z).smul_const (deriv (u s) y))
  have hb (z : ℝ) (hz : z ∈ segment ℝ y x) :
      ‖deriv (u s) z - deriv (u s) y‖ ≤ B * |x-y| := by
    refine (hl z ((convex_Icc ..).segment_subset hy hx hz)).trans ?_
    apply mul_le_mul_of_nonneg_left _ hB.le
    simpa only [Real.norm_eq_abs] using norm_sub_le_of_mem_segment hz
  have h := (convex_segment y x).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ => (hv z).hasDerivWithinAt) hb (left_mem_segment ..) (right_mem_segment ..)
  rw [show u s x - u s y - (x-y) • deriv (u s) y = v x - v y by
    unfold v
    rw [sub_smul]
    abel]
  simpa only [Real.norm_eq_abs, mul_assoc, sq] using h

theorem closed_parabolic_taylor
    (hx : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => deriv (u p.1) p.2) {p | p.1 ∈ Icc 0 S}) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc 0 S, ∀ x ∈ Icc (-R) R, ∀ s ∈ Icc 0 S, ∀ y ∈ Icc (-R) R,
      parabolicDist t x s y ≤ 1 →
      ‖u t x - u s y - (x-y) • deriv (u s) y‖ ≤ C * parabolicDist t x s y ^ 2 := by
  obtain ⟨A,hA,h⟩ := smooth_rectangle_lip (R := R) hc
  obtain ⟨B,hB,h'⟩ := smooth_rectangle_lip (R := R) (u := fun s => deriv (u s))
    hx
  refine ⟨A+B, by positivity, fun t ht x hx s hs y hy _ => ?_⟩
  have ht' : ‖u t x - u s x‖ ≤ A * |t-s| := by
    simpa only [sub_self, abs_zero, max_eq_left (abs_nonneg (t-s))] using h t ht x hx s hs x hx
  have hx' := space_remainder hc hB hs hx hy (fun z hz => by
    simpa only [sub_self, abs_zero, max_eq_right (abs_nonneg (z-y))] using h' s hs z hz s hs y hy)
  rw [show u t x - u s y - (x-y) • deriv (u s) y =
    (u t x - u s x) + (u s x - u s y - (x-y) • deriv (u s) y) by abel, add_mul]
  refine (norm_add_le ..).trans (add_le_add (ht'.trans ?_) (hx'.trans ?_))
  · exact mul_le_mul_of_nonneg_left (time_le_parabolic_sq ..) hA.le
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _)
      (le_add_of_nonneg_left (sqrt_nonneg _)) _) hB.le

end Closed

variable {S R : ℝ} (hS : S < T)
include hS

end GPAM
