module

public import GPAM.Bump
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Normalized spatial profiles before periodic extension

This constructs the functions in §2.1 of `counterexample.tex` on a fundamental
interval of length `2π`. The two disjoint subintervals used for the potential
and the subtraction lie to the left and right of `π` respectively.
-/

public section

open Real Set
open scoped ContDiff

namespace GPAM

/-- The spatial profiles on the real line. All supports are strictly inside
the fundamental interval, so the profiles vanish near the endpoints. -/
structure RealBump (F f c : ℝ → ℝ) : Prop where
  smooth_F : ContDiff ℝ ∞ F
  smooth_c : ContDiff ℝ ∞ c
  support_F : tsupport F ⊆ Ioo (3 * π / 4) (5 * π / 4)
  support_c : tsupport c ⊆ Ioo (3 * π / 4) (5 * π / 4)
  disjoint_F_c : Disjoint (tsupport F) (tsupport c)
  ne_zero_F : F ≠ 0
  nonneg_c : ∀ x, 0 ≤ c x
  f_eq : ∀ x, f x = -deriv (deriv F) x
  integral_f_sq : (∫ x in (0 : ℝ)..2 * π, f x ^ 2) = 2 * π
  integral_c : (∫ x in (0 : ℝ)..2 * π, c x) = ∫ x in (0 : ℝ)..2 * π, F x * f x

theorem bump_interval_subset : Ioo (3 * π / 4) (5 * π / 4) ⊆ Ioo 0 (2 * π) :=
  Ioo_subset_Ioo (by linarith [pi_pos]) (by linarith [pi_pos])

namespace RealBump

variable {F f c : ℝ → ℝ} (h : RealBump F f c)
include h

theorem smooth_f : ContDiff ℝ ∞ f := by
  rw [funext h.f_eq]
  exact ((contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp h.smooth_F).2).2).neg

theorem support_f_subset : tsupport f ⊆ tsupport F := by
  rw [funext h.f_eq, tsupport_fun_neg]
  exact tsupport_deriv_subset.trans tsupport_deriv_subset

theorem support_f : tsupport f ⊆ Ioo (3 * π / 4) (5 * π / 4) :=
  h.support_f_subset.trans h.support_F

theorem disjoint_f_c : Disjoint (tsupport f) (tsupport c) :=
  h.disjoint_F_c.mono_left h.support_f_subset

theorem integral_f : (∫ x in (0 : ℝ)..2 * π, f x) = 0 := by
  rw [funext h.f_eq]
  exact bump_integral_neg_deriv_deriv h.smooth_F (h.support_F.trans bump_interval_subset)

theorem integral_Ff :
    (∫ x in (0 : ℝ)..2 * π, F x * f x) = ∫ x in (0 : ℝ)..2 * π, deriv F x ^ 2 := by
  rw [funext h.f_eq]
  exact bump_integral_mul_neg_deriv_deriv h.smooth_F (h.support_F.trans bump_interval_subset)

theorem integral_c_pos : 0 < ∫ x in (0 : ℝ)..2 * π, c x := by
  rw [h.integral_c, h.integral_Ff]
  have hs := h.support_F.trans bump_interval_subset
  obtain ⟨hd, hd'⟩ := contDiff_infty_iff_deriv.mp h.smooth_F
  exact bump_integral_sq_pos hd'.continuous (tsupport_deriv_subset.trans hs)
    (bump_deriv_ne_zero hd hs h.ne_zero_F)

theorem integral_Ff_sub_c : (∫ x in (0 : ℝ)..2 * π, F x * f x - c x) = 0 := by
  rw [intervalIntegral.integral_sub (f := fun x => F x * f x)
    ((h.smooth_F.continuous.mul h.smooth_f.continuous).intervalIntegrable _ _)
    (h.smooth_c.continuous.intervalIntegrable _ _), h.integral_c, sub_self]

end RealBump

/-- Existence of all three real profiles, including both normalizations. -/
theorem exists_realBump : ∃ F f c, RealBump F f c := by
  have hleft : 3 * π / 4 < π := by linarith [pi_pos]
  have hright : π < 5 * π / 4 := by linarith [pi_pos]
  have hl := Ioo_subset_Ioo (le_refl (3 * π / 4)) hright.le
  have hr := Ioo_subset_Ioo hleft.le (le_refl (5 * π / 4))
  obtain ⟨F, hF, hsF, hne, hsq⟩ := exists_bump_deriv_deriv_sq hleft
    (hl.trans bump_interval_subset) (show 0 < 2 * π by positivity)
  have hs := (hsF.trans hl).trans bump_interval_subset
  obtain ⟨hd, hd'⟩ := contDiff_infty_iff_deriv.mp hF
  have hpos := bump_integral_sq_pos hd'.continuous (tsupport_deriv_subset.trans hs)
    (bump_deriv_ne_zero hd hs hne)
  obtain ⟨c, hc, hsc, hnonneg, hmass⟩ :=
    exists_bump_integral hright (hr.trans bump_interval_subset) hpos
  refine ⟨F, fun x => -deriv (deriv F) x, c, hF, hc, hsF.trans hl, hsc.trans hr,
    ?_, hne, hnonneg, fun _ => rfl, ?_, ?_⟩
  · exact Set.disjoint_left.mpr fun _ hx hy => (hsF hx).2.not_ge (hsc hy).1.le
  · simpa only [neg_sq] using hsq
  · exact hmass.trans (bump_integral_mul_neg_deriv_deriv hF hs).symm

end GPAM
