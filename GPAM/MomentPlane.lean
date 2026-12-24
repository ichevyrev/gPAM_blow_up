module

public import GPAM.Gaussian
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! # The causal heat kernel on the plane

Across time zero and away from the origin, the Gaussian is a smooth flat
function of 4t/x² divided by |x|. This permits smooth corrections supported
on annuli, even when an annulus crosses the initial time.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Real Set Topology Polynomial
open scoped ContDiff

namespace GPAM.Moment

/-- The causal planar kernel, with variance 2t. -/
def heat (t x : ℝ) : ℝ :=
  if 0 < t then (2*√t)⁻¹ * density (x/(2*√t)) else 0

@[simp] theorem heat_zero {t : ℝ} (ht : t ≤ 0) (x : ℝ) : heat t x = 0 :=
  ite_eq_right ht.not_gt

theorem heat_pos {t : ℝ} (ht : 0 < t) (x : ℝ) : 0 < heat t x := by
  rw [heat, ite_eq_left ht]
  exact mul_pos (by positivity) (density_pos _)

theorem heat_integrable (t : ℝ) : Integrable (heat t) := by
  by_cases ht : 0 < t
  · unfold heat
    simpa only [ite_eq_left ht] using!
      (density_integrable.comp_div (by positivity : 2*√t ≠ 0)).const_mul (2*√t)⁻¹
  simp [show heat t = 0 from funext (heat_zero (not_lt.mp ht))]

theorem heat_mass {t : ℝ} (ht : 0 < t) : (∫ x, heat t x) = 1 := by
  simp only [heat,ite_eq_left ht,integral_const_mul,Measure.integral_comp_div,density_mass,
    smul_eq_mul,abs_of_pos (by positivity : 0 < 2*√t),mul_one,inv_mul_cancel₀ (by positivity : 2*√t ≠ 0)]

private theorem sqrt_four : √(4:ℝ) = 2 := by
  rw [show (4:ℝ) = 2^2 by norm_num, sqrt_sq (by norm_num)]

theorem heat_dilation (t x : ℝ) : 2 * heat (4*t) (2*x) = heat t x := by
  by_cases ht : 0 < t
  · rw [heat, ite_eq_left (by positivity),heat,ite_eq_left ht,Real.sqrt_mul (by norm_num)]
    rw [sqrt_four,show 2*x/(2*(2*√t)) = x/(2*√t) by ring]
    ring
  simp only [heat_zero (not_lt.mp ht),heat_zero
    (mul_nonpos_of_nonneg_of_nonpos (by norm_num : (0:ℝ) ≤ 4) (not_lt.mp ht)),mul_zero]

/-- At time t the heat kernel convolution is the Gaussian average
used by the projected equation. -/
theorem heat_average {t : ℝ} (ht : 0 < t) (u : ℝ → ℂ) (x : ℝ) :
    (∫ y : ℝ, heat t y • u (x+y)) = heatAverage t u x := by
  let a := 2*√t
  have ha : 0 < a := by unfold a; positivity
  let g (z : ℝ) := density z • u (x+a*z)
  have he (y : ℝ) : heat t y • u (x+y) = a⁻¹ • g (y/a) := by
    simp only [heat,ite_eq_left ht,g,mul_div_cancel₀ _ ha.ne',smul_smul,a]
  simp only [he, integral_smul,Measure.integral_comp_div,abs_of_pos ha,inv_smul_smul₀ ha.ne']
  rfl

private def flat (p : ℝ[X]) (s : ℝ) := p.eval s⁻¹ * expNegInvGlue s * √s

private theorem flat_continuous (p : ℝ[X]) : Continuous (flat p) :=
  (expNegInvGlue.continuous_polynomial_eval_inv_mul p).mul continuous_sqrt

private def next (p : ℝ[X]) := X^2 * (p - derivative p) + C (2:ℝ)⁻¹ * p * X

private theorem flat_deriv (p : ℝ[X]) (s : ℝ) : HasDerivAt (flat p) (flat (next p) s) s := by
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · have hz (q : ℝ[X]) (x : ℝ) (hx : x ≤ 0) : flat q x = 0 := by
      simp [flat,expNegInvGlue.zero_of_nonpos hx]
    rw [hz _ s hs.le]
    refine (hasDerivAt_const _ 0).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds hs] with t ht using hz _ t ht.le
  · rw [hasDerivAt_iff_tendsto_slope]
    have h := (flat_continuous (p * X)).continuousAt (x := 0)
    have ht : Tendsto (flat (p*X)) (𝓝[≠] 0) (𝓝 (flat (next p) 0)) := by
      simpa only [flat,expNegInvGlue.zero,mul_zero] using h.tendsto.mono_left
        (nhdsWithin_le_nhds (s := {0}ᶜ))
    refine ht.congr fun t => ?_
    simp [flat,slope_def_field,div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm]
  have hd := (expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul p s).mul
    ((hasDerivAt_id' s).sqrt hs.ne')
  apply hd.congr_deriv
  simp only [flat,next,eval_add,eval_mul,eval_C,eval_X]
  have hs' := sq_sqrt hs.le
  have hs0 := sqrt_pos.mpr hs
  field_simp
  ring_nf
  rw [hs']
  ring

private theorem flat_smooth (p : ℝ[X]) : ContDiff ℝ ∞ (flat p) := by
  refine contDiff_infty.mpr fun n => ?_
  induction n generalizing p with
  | zero => simpa only [Nat.cast_zero,contDiff_zero] using flat_continuous p
  | succ n ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_deriv]
    refine ⟨fun s => (flat_deriv p s).differentiableAt,by simp,?_⟩
    rw [show deriv (flat p) = flat (next p) from funext fun s => (flat_deriv p s).deriv]
    exact ih _

private theorem heat_flat (t : ℝ) {x : ℝ} (hx : x ≠ 0) :
    heat t x = (√π)⁻¹ / |x| * flat X (4*t/x^2) := by
  by_cases ht : 0 < t
  · have h : 0 < 4*t/x^2 := by positivity
    have hs : √(4*t/x^2) = 2*√t/|x| := by
      rw [sqrt_div (by positivity),sqrt_sq_eq_abs,sqrt_mul (by norm_num),sqrt_four]
    have he : -1 * (x / (2*√t))^2 = -(4*t/x^2)⁻¹ := by
      rw [div_pow,mul_pow,sq_sqrt ht.le]
      field_simp
      ring
    rw [heat,ite_eq_left ht,density,he,flat,hs,eval_X,expNegInvGlue,ite_eq_right h.not_ge]
    have hx' := abs_pos.mpr hx
    field_simp
    rw [sq_abs, sq_sqrt ht.le]
    ring
  have hn := not_lt.mp ht
  have h : 4*t/x^2 ≤ 0 := div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hn) (sq_nonneg _)
  simp [heat_zero hn,flat,expNegInvGlue.zero_of_nonpos h]

theorem heat_smooth {p : ℝ × ℝ} (hp : p ≠ 0) :
    ContDiffAt ℝ ∞ heat.uncurry p := by
  by_cases hx : p.2 = 0
  · have ht : p.1 ≠ 0 := fun h => hp (Prod.ext h hx)
    rcases lt_or_gt_of_ne ht with hn | ht
    · refine (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [continuousAt_fst.eventually (gt_mem_nhds hn)] with q hq
      exact heat_zero (le_of_lt hq) _
    have hs : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => 2 * √q.1) p :=
      contDiffAt_const.mul (contDiffAt_fst.sqrt ht.ne')
    have hd : ContDiff ℝ ∞ density := by unfold density; fun_prop
    have hh : 2*√p.1 ≠ 0 := by positivity
    refine ((hs.inv hh).mul (hd.contDiffAt.comp p
      (contDiffAt_snd.div hs hh))).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_fst.eventually (lt_mem_nhds ht)] with q hq
    exact ite_eq_left (show 0 < q.1 from hq)
  have hc : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => |q.2|) p := by
    simpa only [norm_eq_abs] using (contDiffAt_snd (𝕜 := ℝ) (p := p) (n := ∞)).norm ℝ hx
  have he : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => 4*q.1/q.2^2) p :=
    (contDiffAt_const.mul contDiffAt_fst).div (contDiffAt_snd.pow 2) (pow_ne_zero _ hx)
  refine ((contDiffAt_const (c := (√π)⁻¹) |>.div hc (abs_ne_zero.mpr hx)).mul
    ((flat_smooth X).contDiffAt.comp p he)).congr_of_eventuallyEq ?_
  filter_upwards [continuousAt_snd.eventually (eventually_ne_nhds hx)] with q hq
  exact heat_flat q.1 hq

end GPAM.Moment
