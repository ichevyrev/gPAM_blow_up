module

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Support
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Compact bumps on an interval

The two spatial bumps of §2.1 of `counterexample.tex` use different normalizations.
The potential is normalized by the energy of its second derivative, and the
nonnegative subtraction is normalized by its integral. The lemmas here allow
either normalization on a subinterval of an arbitrary integration interval.
-/

public section

open Set
open scoped ContDiff

namespace GPAM

variable {a b l r : ℝ} {F : ℝ → ℝ}

/-- A smooth nonnegative bump with closed support strictly inside the given interval. -/
theorem exists_nonneg_bump (hlr : l < r) :
    ∃ B : ℝ → ℝ, ContDiff ℝ ∞ B ∧ tsupport B ⊆ Ioo l r ∧
      (∀ x, 0 ≤ B x) ∧ B ≠ 0 := by
  let B : ContDiffBump ((l + r) / 2) :=
    ⟨(r - l) / 8, (r - l) / 4, by linarith, by linarith⟩
  refine ⟨B, B.contDiff, ?_, B.nonneg', ?_⟩
  · rw [B.tsupport_eq]
    intro x hx
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hx
    change -((r - l) / 4) ≤ x - (l + r) / 2 ∧ x - (l + r) / 2 ≤ (r - l) / 4 at hx
    constructor <;> linarith
  · have hpos := B.pos_of_mem_ball (Metric.mem_ball_self B.rOut_pos)
    exact fun h => hpos.ne' (congrFun h _)

/-- A nonzero differentiable bump cannot have identically zero derivative. -/
theorem bump_deriv_ne_zero (hF : Differentiable ℝ F) (hs : tsupport F ⊆ Ioo a b)
    (hne : F ≠ 0) : deriv F ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hne
  change F x ≠ 0 at hx
  have ha : F a = 0 := image_eq_zero_of_notMem_tsupport (fun h => lt_irrefl _ (hs h).1)
  have hax : a < x := (hs (subset_tsupport F hx)).1
  obtain ⟨y, _, hy⟩ :=
    exists_deriv_eq_slope F hax hF.continuous.continuousOn hF.differentiableOn
  intro h
  have hy0 : deriv F y = 0 := congrFun h y
  rw [hy, ha, sub_zero] at hy0
  exact div_ne_zero hx (sub_ne_zero.mpr hax.ne') hy0

/-- A nonzero continuous bump has positive squared integral on its ambient interval. -/
theorem bump_integral_sq_pos (hF : Continuous F) (hs : tsupport F ⊆ Ioo a b)
    (hne : F ≠ 0) : 0 < ∫ x in a..b, F x ^ 2 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hne
  change F x ≠ 0 at hx
  have h := hs (subset_tsupport F hx)
  exact intervalIntegral.integral_pos (h.1.trans h.2) (hF.pow 2).continuousOn
    (fun y _ => sq_nonneg _) ⟨x, Ioo_subset_Icc_self h, sq_pos_of_ne_zero hx⟩

/-- A smooth potential supported in the smaller interval, with prescribed
positive integral of the square of its second derivative. -/
theorem exists_bump_deriv_deriv_sq (hlr : l < r) (hs : Ioo l r ⊆ Ioo a b)
    {m : ℝ} (hm : 0 < m) :
    ∃ F : ℝ → ℝ, ContDiff ℝ ∞ F ∧ tsupport F ⊆ Ioo l r ∧ F ≠ 0 ∧
      (∫ x in a..b, deriv (deriv F) x ^ 2) = m := by
  obtain ⟨B, hB, hsub, _, hne⟩ := exists_nonneg_bump hlr
  obtain ⟨hd, hd'⟩ := contDiff_infty_iff_deriv.mp hB
  obtain ⟨hdd, hdd'⟩ := contDiff_infty_iff_deriv.mp hd'
  have hs₀ := hsub.trans hs
  have hs₁ := tsupport_deriv_subset.trans hs₀
  have hs₂ := tsupport_deriv_subset.trans hs₁
  have hdne := bump_deriv_ne_zero hd hs₀ hne
  have hddne := bump_deriv_ne_zero hdd hs₁ hdne
  let E := ∫ x in a..b, deriv (deriv B) x ^ 2
  have hE : 0 < E := bump_integral_sq_pos hdd'.continuous hs₂ hddne
  let k := Real.sqrt (m / E)
  have hk : 0 < k := Real.sqrt_pos.mpr (div_pos hm hE)
  refine ⟨fun x => k * B x, contDiff_const.mul hB,
    tsupport_mul_subset_right.trans hsub, ?_, ?_⟩
  · obtain ⟨x, hx⟩ := Function.ne_iff.mp hne
    exact fun h => mul_ne_zero hk.ne' hx (congrFun h x)
  · simp only [deriv_const_mul_field', mul_pow, intervalIntegral.integral_const_mul]
    exact (congrArg (· * E) (Real.sq_sqrt (div_pos hm hE).le)).trans
      (div_mul_cancel₀ _ hE.ne')

/-- A smooth nonnegative bump on the smaller interval of prescribed positive mass. -/
theorem exists_bump_integral (hlr : l < r) (hs : Ioo l r ⊆ Ioo a b)
    {m : ℝ} (hm : 0 < m) :
    ∃ c : ℝ → ℝ, ContDiff ℝ ∞ c ∧ tsupport c ⊆ Ioo l r ∧ (∀ x, 0 ≤ c x) ∧
      (∫ x in a..b, c x) = m := by
  obtain ⟨B, hB, hsub, hnonneg, hne⟩ := exists_nonneg_bump hlr
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hne
  change B x ≠ 0 at hx
  have h := hs (hsub (subset_tsupport B hx))
  let M := ∫ y in a..b, B y
  have hM : 0 < M := intervalIntegral.integral_pos (h.1.trans h.2) hB.continuous.continuousOn
    (fun y _ => hnonneg y) ⟨x, Ioo_subset_Icc_self h, (hnonneg x).lt_of_ne hx.symm⟩
  refine ⟨fun y => (m / M) * B y, contDiff_const.mul hB, tsupport_mul_subset_right.trans hsub,
    fun y => mul_nonneg (div_pos hm hM).le (hnonneg y), ?_⟩
  rw [intervalIntegral.integral_const_mul]
  exact div_mul_cancel₀ _ hM.ne'

/-- The second derivative of an interior bump integrates to zero. -/
theorem bump_integral_neg_deriv_deriv (hF : ContDiff ℝ ∞ F) (hs : tsupport F ⊆ Ioo a b) :
    (∫ x in a..b, -deriv (deriv F) x) = 0 := by
  obtain ⟨hd, hd'⟩ := contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hF).2
  have ha : deriv F a = 0 := deriv_of_notMem_tsupport (fun h => lt_irrefl _ (hs h).1)
  have hb : deriv F b = 0 := deriv_of_notMem_tsupport (fun h => lt_irrefl _ (hs h).2)
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_deriv_eq_sub
    (fun x _ => hd x) (hd'.continuous.intervalIntegrable a b), ha, hb, sub_zero, neg_zero]

/-- Integration by parts with vanishing boundary terms. -/
theorem bump_integral_mul_neg_deriv_deriv (hF : ContDiff ℝ ∞ F) (hs : tsupport F ⊆ Ioo a b) :
    (∫ x in a..b, F x * -deriv (deriv F) x) = ∫ x in a..b, deriv F x ^ 2 := by
  obtain ⟨hd, hd'⟩ := contDiff_infty_iff_deriv.mp hF
  obtain ⟨hdd, hdd'⟩ := contDiff_infty_iff_deriv.mp hd'
  have ha : F a = 0 := image_eq_zero_of_notMem_tsupport (fun h => lt_irrefl _ (hs h).1)
  have hb : F b = 0 := image_eq_zero_of_notMem_tsupport (fun h => lt_irrefl _ (hs h).2)
  have hp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun x _ => (hd x).hasDerivAt) (fun x _ => (hdd x).hasDerivAt)
    (hd'.continuous.intervalIntegrable a b) (hdd'.continuous.intervalIntegrable a b)
  simp only [mul_neg, intervalIntegral.integral_neg, hp, ha, hb, zero_mul,
    sub_zero, zero_sub, neg_neg, sq]

end GPAM
