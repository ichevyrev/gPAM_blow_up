module

public import GPAM.Oscillation
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.PSeries

/-! The Fourier coefficients of the single smooth bump in Lemma 2.1.
Only the zero mode is lost on subtracting the spatial mean. -/

@[expose] public section
noncomputable section

open Real Filter Topology Set MeasureTheory AddCircle
open scoped ContDiff

namespace GPAM

def coeff (u : ℝ → ℂ) : ℤ → ℂ := fourierCoeffOn two_pi_pos u

theorem coeff_bdd (u : ℝ → ℂ) : ∃ C : ℝ, ∀ n : ℤ, ‖coeff u n‖ ≤ C := by
  refine ⟨‖1 / (2 * π - 0)‖ * (∫ x in (0 : ℝ)..2 * π, ‖u x‖), fun n => ?_⟩
  rw [coeff, fourierCoeffOn_eq_integral, norm_smul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply (intervalIntegral.norm_integral_le_integral_norm two_pi_pos.le).trans
  simp only [norm_smul, fourier_apply, Circle.norm_coe, one_mul, le_refl]

theorem deriv_periodic {u : ℝ → ℂ} (hp : Function.Periodic u (2 * π)) :
    Function.Periodic (deriv u) (2 * π) := by
  intro t
  rw [← deriv_comp_add_const, show (fun x => u (x + 2 * π)) = u from funext hp]

theorem coeff_deriv_norm {u : ℝ → ℂ} (hu : ContDiff ℝ ∞ u)
    (hp : Function.Periodic u (2 * π)) {n : ℤ} (hn : n ≠ 0) :
    ‖coeff (deriv u) n‖ = |(n : ℝ)| * ‖coeff u n‖ := by
  obtain ⟨hd, hdc⟩ := contDiff_infty_iff_deriv.mp hu
  have he : u (2 * π) = u 0 := by simpa only [zero_add] using hp 0
  have h := fourierCoeffOn_of_hasDerivAt two_pi_pos hn
    (fun x _ => (hd x).hasDerivAt) (hdc.continuous.intervalIntegrable _ _)
  change ‖fourierCoeffOn _ _ _‖ = _ * ‖fourierCoeffOn _ _ _‖
  rw [h, he, sub_self, mul_zero, zero_sub]
  simp only [Complex.ofReal_zero, sub_zero, norm_mul, norm_neg, norm_div, norm_one,
    Complex.norm_I, mul_one, Complex.norm_intCast, Complex.norm_real, Complex.ofReal_mul,
    Complex.ofReal_ofNat, Complex.norm_ofNat, Real.norm_of_nonneg Real.pi_pos.le]
  have hp0 := Real.pi_pos
  have hn0 : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
  field_simp

theorem coeff_summable {u : ℝ → ℂ} (hu : ContDiff ℝ ∞ u)
    (hp : Function.Periodic u (2 * π)) : Summable (coeff u) := by
  have hdu := (contDiff_infty_iff_deriv.mp hu).2
  obtain ⟨C, hC⟩ := coeff_bdd (deriv (deriv u))
  apply Summable.of_norm_bounded_eventually
    ((Real.summable_one_div_int_pow.mpr (by decide : 1 < 2)).mul_left C)
  filter_upwards [(finite_singleton (0 : ℤ)).compl_mem_cofinite] with n hn
  have he := hC n
  rw [coeff_deriv_norm hdu (deriv_periodic hp) hn, coeff_deriv_norm hu hp hn,
    ← mul_assoc, ← sq, sq_abs] at he
  rw [← mul_div_assoc, mul_one, le_div_iff₀ (sq_pos_of_ne_zero (Int.cast_ne_zero.mpr hn)),
    mul_comm]
  exact he

theorem coeff_moment {u : ℝ → ℂ} (hu : ContDiff ℝ ∞ u)
    (hp : Function.Periodic u (2 * π)) (k : ℕ) :
    Summable (fun n : ℤ => |(n : ℝ)| ^ k * ‖coeff u n‖) := by
  induction k generalizing u with
  | zero => simpa only [pow_zero, one_mul] using (coeff_summable hu hp).norm
  | succ k ih =>
    apply Summable.of_norm_bounded_eventually
      (ih (contDiff_infty_iff_deriv.mp hu).2 (deriv_periodic hp))
    filter_upwards [(finite_singleton (0 : ℤ)).compl_mem_cofinite] with n hn
    rw [coeff_deriv_norm hu hp hn, Real.norm_of_nonneg (by positivity), pow_succ, mul_assoc]

theorem hasSum_coeff {u : ℝ → ℂ} (hu : ContDiff ℝ ∞ u)
    (hp : Function.Periodic u (2 * π)) (x : ℝ) :
    HasSum (fun n => coeff u n * direction (n * x)) (u x) := by
  let _ : Fact (0 < 2 * π) := ⟨two_pi_pos⟩
  let g : C(AddCircle (2 * π), ℂ) :=
    ⟨liftIoc _ 0 u, liftIoc_continuous (hp 0).symm hu.continuous.continuousOn⟩
  have hg (y : ℝ) : g y = u y := by
    have hk : Function.Periodic (fun w : ℝ => (g w, u w)) (2 * π) := by
      intro w
      simp only [coe_add, coe_period, add_zero, hp w]
    obtain ⟨z, hz, h⟩ := hk.exists_mem_Ioc two_pi_pos y 0
    exact (congrArg Prod.fst h).trans ((liftIoc_coe_apply hz).trans (congrArg Prod.snd h).symm)
  have hc : fourierCoeff (⇑g) = coeff u := by
    ext1 n
    rw [fourierCoeff_eq_intervalIntegral _ _ 0, coeff, fourierCoeffOn_eq_integral]
    simp only [fourier_coe_apply, sub_zero, zero_add, hg]
  have h := has_pointwise_sum_fourier_series_of_summable
    (f := g) (hc.symm ▸ coeff_summable hu hp) (x : AddCircle (2 * π))
  rw [hg] at h
  convert h using 1
  funext n
  rw [hc, fourier_coe_apply, smul_eq_mul, direction, circleMap, Complex.ofReal_one,
    zero_add, one_mul, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Complex.ofReal_intCast]
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  congr 2
  field_simp

/-- The nonconstant forcing before multiplication by the first spatial mode. -/
def shape (f : ℝ → ℝ) (x : ℝ) : ℂ := ((per f x ^ 2 - 1 : ℝ) : ℂ)

theorem shape_periodic (f : ℝ → ℝ) : Function.Periodic (shape f) (2 * π) := by
  intro x
  rw [shape, shape, per_periodic]

namespace RealBump

variable {F f c : ℝ → ℝ} (h : RealBump F f c)
include h

theorem shape_smooth : ContDiff ℝ ∞ (shape f) := by
  exact Complex.ofRealCLM.contDiff.comp
    (((per_smooth h.support_f h.smooth_f).pow 2).sub contDiff_const)

theorem shape_zero : coeff (shape f) 0 = 0 := by
  have hc := (per_smooth h.support_f h.smooth_f).continuous
  have hi : (∫ x in (0 : ℝ)..2 * π, per f x ^ 2) = 2 * π := by
    refine (intervalIntegral.integral_congr ?_).trans h.integral_f_sq
    intro x hx
    exact congrArg (· ^ 2) (per_eqOn h.support_f hx)
  rw [coeff, fourierCoeffOn_eq_integral]
  simp only [neg_zero, fourier_zero, one_smul, shape]
  rw [intervalIntegral.integral_ofReal, intervalIntegral.integral_sub
    (f := fun x => per f x ^ 2) (g := fun _ => (1 : ℝ))
    ((hc.pow 2).intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
    hi, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one,
    sub_self, Complex.ofReal_zero, smul_zero]

end RealBump
end GPAM
