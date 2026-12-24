module

public import GPAM.MomentCutoff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Periodic heat kernel and Gaussian convolution

An integral over the line is the integral over one period of the sum
of translates. Applying this identity to the planar heat kernel and to
its product with a periodic function gives the mass and the convolution
normalisation without a Fourier series convention.
-/

@[expose] public section
noncomputable section

open MeasureTheory Real Set
open scoped ENNReal

namespace GPAM.Moment

def periodize (f : Plane → ℝ) (t x : ℝ) : ℝ :=
  ∑' n : ℤ, f (t,x + (n:ℝ) * (2 * π))

theorem periodize_periodic (f : Plane → ℝ) (t : ℝ) :
    Function.Periodic (periodize f t) (2*π) := by
  intro x
  refine (tsum_congr ?_).trans ((Equiv.addRight (1:ℤ)).tsum_eq
    (fun n : ℤ => f (t,x + (n:ℝ)*(2*π))))
  intro n
  simp only [Equiv.coe_addRight,Int.cast_add,Int.cast_one]
  congr 2
  ring

private def periods : ℤ ≃ (AddSubgroup.zmultiples (2 * π)) :=
  Equiv.ofInjective (fun n : ℤ => n • (2 * π)) (zsmul_left_strictMono two_pi_pos).injective

private theorem periods_apply (n : ℤ) (x : ℝ) : periods n +ᵥ x = x + (n:ℝ) * (2 * π) := by
  change n • (2 * π) + x = _
  rw [zsmul_eq_mul,add_comm]

theorem integral_periodize {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : Integrable f) :
    (∫ x in Ioc (0:ℝ) (2*π), ∑' n : ℤ, f (x + (n:ℝ) * (2*π))) = ∫ x, f x := by
  have hd : IsAddFundamentalDomain (AddSubgroup.zmultiples (2*π)) (Ioc (0:ℝ) (2*π)) :=
    by simpa using isAddFundamentalDomain_Ioc two_pi_pos 0
  have ha := hd.lintegral_eq_tsum'' (fun x => ‖f x‖ₑ)
  have he := hd.integral_eq_tsum'' f hf
  rw [← periods.tsum_eq] at ha he
  simp only [periods_apply] at ha he
  rw [he]
  refine integral_tsum (fun n => (hf.comp_add_right ((n:ℝ) * (2*π))).aestronglyMeasurable.restrict) ?_
  rw [← ha]
  exact hf.hasFiniteIntegral.ne

theorem periodic_heat_mass {t : ℝ} (ht : 0 < t) :
    (∫ y in Ioc (0:ℝ) (2*π), periodize heat.uncurry t y) = 1 :=
  (integral_periodize (heat_integrable t)).trans (heat_mass ht)

theorem periodic_heat_zero {t : ℝ} (ht : t ≤ 0) : periodize heat.uncurry t = 0 := by
  funext x
  simp [periodize,heat_zero ht]

theorem periodic_heat_integrable (t : ℝ) :
    IntegrableOn (periodize heat.uncurry t) (Ioc 0 (2*π)) := by
  rcases le_or_gt t 0 with ht|ht
  · simp [periodic_heat_zero ht,IntegrableOn]
  by_contra hn
  exact one_ne_zero ((periodic_heat_mass ht).symm.trans (integral_undef hn))

theorem heat_even (t y : ℝ) : heat t (-y) = heat t y := by
  simp only [heat,density,neg_div,neg_sq]

theorem periodic_heat_convolution_bounded {t : ℝ} (ht : 0 < t)
    {u : ℝ → ℂ} (hu : Measurable u) (hp : Function.Periodic u (2*π))
    {B : ℝ} (hb : ∀ y, ‖u y‖ ≤ B) (x : ℝ) :
    (∫ y in Ioc (0:ℝ) (2*π), periodize heat.uncurry t (x-y) • u y) = heatAverage t u x := by
  let f (y : ℝ) := heat t (x-y) • u y
  have hi : Integrable f :=
    ((heat_integrable t).comp_sub_left x).smul_bdd B hu.aestronglyMeasurable (ae_of_all _ hb)
  have he : (∫ y, f y) = heatAverage t u x := by
    rw [← integral_add_left_eq_self f x,← heat_average ht]
    simp only [f,sub_add_cancel_left,heat_even]
  refine Eq.trans ?_ ((integral_periodize hi).trans he)
  apply setIntegral_congr_fun measurableSet_Ioc
  intro y _
  dsimp only
  rw [← (Equiv.neg ℤ).tsum_eq]
  have hs (n : ℤ) : x - (y + ((-n:ℤ):ℝ) * (2*π)) = x - y + (n:ℝ) * (2*π) := by
    rw [Int.cast_neg]
    ring
  simp only [periodize,Function.uncurry_apply_pair,Complex.real_smul,Complex.ofReal_tsum,
    Equiv.neg_apply,f,hp.int_mul _ _,hs,tsum_mul_right]

theorem periodic_heat_convolution {t : ℝ} (ht : 0 < t)
    {u : ℝ → ℂ} (hu : Continuous u) (hp : Function.Periodic u (2*π)) (x : ℝ) :
    (∫ y in Ioc (0:ℝ) (2*π), periodize heat.uncurry t (x-y) • u y) = heatAverage t u x := by
  obtain ⟨B,_,hb⟩ := (hp.isBounded_of_continuous two_pi_pos.ne' hu).exists_pos_norm_le
  exact periodic_heat_convolution_bounded ht hu.measurable hp (fun y => hb _ ⟨y,rfl⟩) x

end GPAM.Moment
