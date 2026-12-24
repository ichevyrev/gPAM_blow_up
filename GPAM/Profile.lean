module

public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Module

/-! The radial heat equation and the obstruction to continuation.
The target plane is ℂ regarded as a real normed space. -/

@[expose] public section
noncomputable section

open Real Filter Topology Set
namespace GPAM

def radius (T t : ℝ) : ℝ := Real.exp ((T - t)⁻¹)

def amplitude (T t : ℝ) : ℝ := radius T t * (1 + ((T - t)⁻¹) ^ 2)

def direction : ℝ → ℂ := circleMap 0 1

def radial (T t x : ℝ) : ℂ := radius T t • direction x

theorem radius_pos (T t : ℝ) : 0 < radius T t := Real.exp_pos _

theorem norm_direction (x : ℝ) : ‖direction x‖ = 1 := by
  rw [direction, norm_circleMap_zero, abs_one]

theorem norm_radial (T t x : ℝ) : ‖radial T t x‖ = radius T t := by
  rw [radial, norm_smul, norm_direction, mul_one, Real.norm_eq_abs, abs_of_pos (radius_pos _ _)]

theorem radius_hasDerivAt {T t : ℝ} (ht : t < T) :
    HasDerivAt (radius T) (radius T t * ((T - t)⁻¹)^2) t := by
  have h := (((hasDerivAt_id' t).const_sub T).inv (sub_pos.mpr ht).ne').exp
  unfold radius
  simpa only [Pi.inv_apply, inv_pow, neg_neg, one_div] using h

theorem direction_hasDerivAt (x : ℝ) :
    HasDerivAt direction (direction x * Complex.I) x :=
  hasDerivAt_circleMap 0 1 x

theorem direction_second (x : ℝ) :
    HasDerivAt (deriv direction) (-direction x) x := by
  rw [show deriv direction = fun y => direction y * Complex.I from
    funext fun y => (direction_hasDerivAt y).deriv]
  simpa only [mul_assoc, Complex.I_mul_I, mul_neg_one] using
    (direction_hasDerivAt x).mul_const Complex.I

theorem radial_time {T t : ℝ} (ht : t < T) (x : ℝ) :
    HasDerivAt (fun s => radial T s x)
      ((radius T t * ((T - t)⁻¹)^2) • direction x) t :=
  (radius_hasDerivAt ht).smul_const _

theorem radial_space (T t x : ℝ) :
    HasDerivAt (radial T t) (radius T t • deriv direction x) x := by
  unfold radial
  simpa only [Pi.smul_def] using
    (direction_hasDerivAt x).differentiableAt.hasDerivAt.const_smul (radius T t)

theorem radial_second (T t x : ℝ) :
    HasDerivAt (deriv (radial T t)) (-radial T t x) x := by
  rw [show deriv (radial T t) = fun y => radius T t • deriv direction y from
    funext fun y => (radial_space T t y).deriv]
  simpa only [radial, smul_neg, Pi.smul_def] using (direction_second x).const_smul (radius T t)

/-- The heat operator on functions on the spatial cover. The derivative
lemmas above also record the existence of the partial derivatives. -/
def heat (u : ℝ → ℝ → ℂ) (t x : ℝ) : ℂ :=
  deriv (fun s => u s x) t - deriv (deriv (u t)) x

theorem heat_radial {T t : ℝ} (ht : t < T) (x : ℝ) :
    heat (radial T) t x = amplitude T t • direction x := by
  rw [heat, (radial_time ht x).deriv, (radial_second T t x).deriv,
    sub_neg_eq_add, radial, ← add_smul, amplitude]
  congr 1
  ring

theorem radius_tendsto (T : ℝ) : Tendsto (radius T) (𝓝[<] T) atTop := by
  have h : Tendsto (fun t => T - t) (𝓝[<] T) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hcont : ContinuousWithinAt (fun t => T - t) (Iio T) T := by fun_prop
      simpa only [sub_self] using hcont.tendsto
    · filter_upwards [self_mem_nhdsWithin] with t ht using sub_pos.mpr ht
  exact Real.tendsto_exp_atTop.comp (tendsto_inv_nhdsGT_zero.comp h)

/-- The estimate is uniform over the spatial circle. -/
theorem uniform_explosion {T t₀ C : ℝ} {v : ℝ → ℝ → ℂ}
    (hstart : t₀ < T) (hb : ∀ t ∈ Ico t₀ T, ∀ x, ‖v t x‖ ≤ C) (M : ℝ) :
    ∀ᶠ t in 𝓝[<] T, ∀ x, M < ‖radial T t x + v t x‖ := by
  filter_upwards [(radius_tendsto T).eventually (eventually_gt_atTop (M + C)),
    Ico_mem_nhdsLT hstart] with t hr ht x
  have h := norm_sub_le (radial T t x + v t x) (v t x)
  rw [add_sub_cancel_right, norm_radial] at h
  exact lt_of_add_lt_add_right (hr.trans_le (h.trans (add_le_add le_rfl (hb t ht x))))

/-- Even extension at one fixed angle is impossible. -/
theorem no_continuation {T t₀ C : ℝ} {v : ℝ → ℝ → ℂ}
    (hstart : t₀ < T) (hb : ∀ t ∈ Ico t₀ T, ∀ x, ‖v t x‖ ≤ C) (x : ℝ) :
    ¬ ∃ w : ℝ → ℂ, ContinuousWithinAt w (Iio T) T ∧
        ∀ᶠ t in 𝓝[<] T, w t = radial T t x + v t x := by
  rintro ⟨w, hw, hmatch⟩
  have hs : ∀ᶠ t in 𝓝[<] T, ‖w t‖ < ‖w T‖ + 1 :=
    hw.norm.tendsto.eventually (gt_mem_nhds (lt_add_one _))
  obtain ⟨t, hlt, heq, hgt⟩ :=
    (hs.and (hmatch.and (uniform_explosion hstart hb (‖w T‖ + 1)))).exists
  rw [heq] at hlt
  exact (not_lt_of_ge (hgt x).le) hlt

end GPAM
