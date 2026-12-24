module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# The scalar heat response

In §2.2 of `counterexample.tex` the heat semigroup acts on a nonzero Fourier
mode of frequency `k` by multiplication by `exp (-(k²)h)`. Differentiating
its causal time integral puts the derivatives on the forcing coefficient.
Integration by parts in the delay variable then gives the evolution equation.
-/

public section
noncomputable section

open Real Set MeasureTheory Filter Topology
open scoped ContDiff

namespace GPAM

/-- The causal response of a single heat mode to the time coefficient `a`. -/
@[expose] def decayResponse (a : ℝ → ℝ) (k t : ℝ) : ℝ :=
  ∫ h in Ioi (0 : ℝ), a (t - h) * exp (-(k ^ 2) * h)

variable {a : ℝ → ℝ} {k M : ℝ}

private theorem norm_response_integrand_le (hM : ∀ s, |a s| ≤ M) (k t h : ℝ) :
    ‖a (t - h) * exp (-(k ^ 2) * h)‖ ≤ M * exp (-(k ^ 2) * h) := by
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
  exact mul_le_mul_of_nonneg_right (hM _) (exp_pos _).le

private theorem integrable_response_majorant (hk : k ≠ 0) (M : ℝ) :
    Integrable (fun h ↦ M * exp (-(k ^ 2) * h)) (volume.restrict (Ioi (0 : ℝ))) :=
  (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (sq_pos_of_ne_zero hk)) 0).const_mul M

theorem abs_decayResponse_le (hk : k ≠ 0) (hM : ∀ s, |a s| ≤ M) (t : ℝ) :
    |decayResponse a k t| ≤ M / k ^ 2 := by
  rw [← Real.norm_eq_abs, decayResponse]
  apply (norm_integral_le_of_norm_le (integrable_response_majorant hk M)
    (Eventually.of_forall (norm_response_integrand_le hM k t))).trans_eq
  rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr (sq_pos_of_ne_zero hk)),
    mul_zero, exp_zero, neg_div_neg_eq, mul_one_div]

theorem integrable_decayResponse (ha : Continuous a) (hc : HasCompactSupport a)
    (hk : k ≠ 0) (t : ℝ) :
    IntegrableOn (fun h ↦ a (t - h) * exp (-(k ^ 2) * h)) (Ioi 0) := by
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous ha
  have hC' : ∀ s, |a s| ≤ C := by simpa only [Real.norm_eq_abs] using hC
  exact (integrable_response_majorant hk C).mono' (by fun_prop)
    (Eventually.of_forall (norm_response_integrand_le hC' k t))

/-- The response vanishes whenever the entire forcing history vanishes. -/
theorem decayResponse_eq_zero_of_past {t : ℝ} (k : ℝ) (h : ∀ s ≤ t, a s = 0) :
    decayResponse a k t = 0 := by
  unfold decayResponse
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro u hu
  rw [h _ (sub_le_self t (le_of_lt hu)), zero_mul]

theorem hasDerivAt_decayResponse_deriv (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a)
    (hk : k ≠ 0) (t : ℝ) :
    HasDerivAt (decayResponse a k) (decayResponse (deriv a) k t) t := by
  obtain ⟨hd, hd'⟩ := contDiff_infty_iff_deriv.mp ha
  obtain ⟨C, hC⟩ := hc.deriv.exists_bound_of_continuous hd'.continuous
  have hC' : ∀ s, |deriv a s| ≤ C := by simpa only [Real.norm_eq_abs] using hC
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun x h : ℝ ↦ a (x - h) * exp (-(k ^ 2) * h))
    (F' := fun x h : ℝ ↦ deriv a (x - h) * exp (-(k ^ 2) * h))
    (s := univ) (x₀ := t) univ_mem ?_ (integrable_decayResponse ha.continuous hc hk t)
    ?_ ?_ (integrable_response_majorant hk C) ?_).2
  · exact Eventually.of_forall fun x ↦
      (integrable_decayResponse ha.continuous hc hk x).aestronglyMeasurable
  · exact (integrable_decayResponse hd'.continuous hc.deriv hk t).aestronglyMeasurable
  · exact Eventually.of_forall fun h x _ ↦ norm_response_integrand_le hC' k x h
  · refine Eventually.of_forall fun h x _ ↦ ?_
    have d := (hd (x - h)).hasDerivAt.comp x ((hasDerivAt_id' x).sub_const h)
    simpa only [Function.comp_def, mul_one] using d.mul_const (exp (-(k ^ 2) * h))

/-- Integrating by parts in the delay variable identifies the forcing term. -/
theorem decayResponse_deriv_eq (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a)
    (hk : k ≠ 0) (t : ℝ) :
    decayResponse (deriv a) k t = a t - k ^ 2 * decayResponse a k t := by
  obtain ⟨hd, hd'⟩ := contDiff_infty_iff_deriv.mp ha
  let F (h : ℝ) := a (t - h) * exp (-(k ^ 2) * h)
  let G (h : ℝ) := deriv a (t - h) * exp (-(k ^ 2) * h)
  have hF : IntegrableOn F (Ioi 0) := integrable_decayResponse ha.continuous hc hk t
  have hG : IntegrableOn G (Ioi 0) := integrable_decayResponse hd'.continuous hc.deriv hk t
  have hlim : Tendsto F atTop (𝓝 0) := by
    obtain ⟨B, hB⟩ := (show IsCompact (tsupport a) from hc).bddBelow
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (t - B)] with h hh
    have hz : a (t - h) = 0 := image_eq_zero_of_notMem_tsupport
      (fun hm ↦ (not_le_of_gt (show t - h < B by linarith)) (hB hm))
    dsimp only [F]
    rw [hz, zero_mul]
  have hderiv (h : ℝ) (_ : h ∈ Ici (0 : ℝ)) :
      HasDerivAt F (-G h - k ^ 2 * F h) h := by
    have d := (hd (t - h)).hasDerivAt.comp h ((hasDerivAt_id' h).const_sub t)
    have e := (hasDerivAt_const_mul (-(k ^ 2)) (x := h)).exp
    apply (d.mul e).congr_deriv
    dsimp only [F, G, Function.comp_apply]
    ring
  have h := integral_Ioi_of_hasDerivAt_of_tendsto'
    (f' := fun h ↦ -G h - k ^ 2 * F h) hderiv (hG.neg.sub (hF.const_mul _)) hlim
  have hneg : IntegrableOn (fun h ↦ -G h) (Ioi 0) := hG.neg
  rw [integral_sub hneg (hF.const_mul _), integral_neg, integral_const_mul,
    show F 0 = a t by simp [F]] at h
  change (∫ h in Ioi (0 : ℝ), G h) = a t - k ^ 2 * (∫ h in Ioi (0 : ℝ), F h)
  linarith

end GPAM
