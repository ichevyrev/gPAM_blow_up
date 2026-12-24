module

public import GPAM.Potential
public import GPAM.Primitive
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Spatial testing of a single frequency

For the estimates of §3 of `counterexample.tex` we keep time fixed. The same
constant works for all positive frequencies and test scales. The test function
is taken on the real cover, so integration by parts is over the real line.
-/

public section

open Real MeasureTheory
open scoped ContDiff

namespace GPAM

variable {F f c G g φ : ℝ → ℝ} {C n : ℝ}

/-- The direct estimate for any bounded profile and integrable test. -/
theorem abs_integral_dilate_le (hg : ∀ x, |g x| ≤ C) (hφ : Integrable φ) (n : ℝ) :
    |∫ x, g (n * x) * φ x| ≤ C * ∫ x, |φ x| := by
  rw [← Real.norm_eq_abs, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hφ.abs.const_mul C) (Filter.Eventually.of_forall ?_)
  intro x
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right (hg _) (abs_nonneg _)

/-- Integration by parts for a dilation, without dividing by the frequency. -/
theorem integral_deriv_dilate (hd : ∀ x, HasDerivAt G (g x) x) (hg : Continuous g)
    (hφ : ContDiff ℝ 1 φ) (hs : HasCompactSupport φ) (n : ℝ) :
    n * (∫ x, g (n * x) * φ x) = -(∫ x, G (n * x) * deriv φ x) := by
  have hG : Continuous G := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have hdil : Continuous (fun x : ℝ => n * x) := continuous_const.mul continuous_id
  have hu : ∀ x, HasDerivAt (fun y => G (n * y)) (n * g (n * x)) x :=
    fun x => ((hd (n * x)).comp x (hasDerivAt_const_mul n)).congr_deriv (mul_comm _ _)
  have heq := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := fun x => G (n * x)) (u' := fun x => n * g (n * x)) (v := φ) (v' := deriv φ)
    (fun x _ => hu x) (fun x _ => (hφ.differentiable_one x).hasDerivAt)
    (((hG.comp hdil).mul hφ.continuous_deriv_one).integrable_of_hasCompactSupport
      hs.deriv.mul_left)
    (((continuous_const.mul (hg.comp hdil)).mul hφ.continuous).integrable_of_hasCompactSupport
      hs.mul_left)
    (((hG.comp hdil).mul hφ.continuous).integrable_of_hasCompactSupport hs.mul_left)
  simp only [mul_assoc, integral_const_mul] at heq
  rw [heq, neg_neg]

/-- Two integrations by parts for the driver profile. -/
theorem integral_neg_deriv_deriv_dilate (hF : ContDiff ℝ ∞ F)
    (hf : ∀ x, f x = -deriv (deriv F) x) (hφ : ContDiff ℝ 2 φ)
    (hs : HasCompactSupport φ) (n : ℝ) :
    n ^ 2 * (∫ x, f (n * x) * φ x) = -(∫ x, F (n * x) * deriv (deriv φ) x) := by
  obtain ⟨hd, hd'⟩ := contDiff_infty_iff_deriv.mp hF
  obtain ⟨hdd, hdd'⟩ := contDiff_infty_iff_deriv.mp hd'
  have h₁ := integral_deriv_dilate (fun x => (hdd x).hasDerivAt) hdd'.continuous
    (hφ.of_le one_le_two) hs n
  have h₂ := integral_deriv_dilate (fun x => (hd x).hasDerivAt) hd'.continuous
    (show ContDiff ℝ 1 (deriv φ) from hφ.deriv') hs.deriv n
  simp only [hf, neg_mul, integral_neg, sq, mul_assoc n n, mul_neg, h₁, neg_neg, h₂]

/-- Combine the direct estimate and the estimate after moving `k` derivatives
onto the spatial slice of a rescaled test. -/
theorem abs_integral_dilate_le_min {ψ : ℝ → ℝ} {D δ : ℝ} (k : ℕ)
    (hC : 0 ≤ C) (hg : ∀ x, |g x| ≤ C) (hG : ∀ x, |G x| ≤ C)
    (hn : 0 < n) (hδ : 0 < δ) (hD : 0 ≤ D)
    (hφ : Integrable φ) (hψ : Integrable ψ)
    (hb : (∫ x, |φ x|) ≤ D / δ ^ 2) (hb' : (∫ x, |ψ x|) ≤ D / δ ^ (2 + k))
    (heq : n ^ k * (∫ x, g (n * x) * φ x) = -(∫ x, G (n * x) * ψ x)) :
    |∫ x, g (n * x) * φ x| ≤ C * (D / δ ^ 2) * min 1 ((δ * n) ^ k)⁻¹ := by
  rw [mul_min_of_nonneg _ _ (by positivity), mul_one]
  refine le_min ((abs_integral_dilate_le hg hφ n).trans (mul_le_mul_of_nonneg_left hb hC)) ?_
  apply (mul_le_mul_iff_right₀ (pow_pos hn k)).mp
  calc
    _ = |∫ x, G (n * x) * ψ x| := by
      rw [← abs_of_pos (pow_pos hn k), ← abs_mul, heq, abs_neg]
    _ ≤ C * (D / δ ^ (2 + k)) :=
      (abs_integral_dilate_le hG hψ n).trans (mul_le_mul_of_nonneg_left hb' hC)
    _ = _ := by
      rw [mul_pow, pow_add]
      field_simp

namespace RealBump

variable (h : RealBump F f c)
include h

/-- Spatial estimate for a single frequency of `ξ`, before its amplitude is applied.
The test assumptions are exactly the zeroth and second spatial L¹ bounds at fixed time. -/
theorem first_test_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ n δ : ℝ, 0 < n → 0 < δ → ∀ D : ℝ, 0 ≤ D →
      ∀ φ : ℝ → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
      (∫ x, |φ x|) ≤ D / δ ^ 2 → (∫ x, |deriv (deriv φ) x|) ≤ D / δ ^ 4 →
      |∫ x, per f (n * x) * φ x| ≤ C * (D / δ ^ 2) * min 1 ((δ * n) ^ 2)⁻¹ := by
  have hF := per_smooth h.support_F h.smooth_F
  have hf := per_smooth h.support_f h.smooth_f
  obtain ⟨A, hA, ha⟩ := periodic_abs_bound two_pi_pos.ne' (per_periodic f) hf.continuous
  obtain ⟨B, _, hb⟩ := periodic_abs_bound two_pi_pos.ne' (per_periodic F) hF.continuous
  have hC := hA.trans_le (le_max_left A B)
  refine ⟨max A B, hC, ?_⟩
  intro n δ hn hδ D hD φ hφ hs h₀ h₂
  have hφ' : ContDiff ℝ 1 (deriv φ) := hφ.deriv'
  exact abs_integral_dilate_le_min 2 hC.le (fun x => (ha x).trans (le_max_left _ _))
    (fun x => (hb x).trans (le_max_right _ _)) hn hδ hD
    (hφ.continuous.integrable_of_hasCompactSupport hs)
    (hφ'.continuous_deriv_one.integrable_of_hasCompactSupport hs.deriv.deriv) h₀ h₂
    (integral_neg_deriv_deriv_dilate hF (per_neg_deriv_deriv h.support_F h.f_eq) hφ hs n)

/-- Spatial estimate for a single frequency of `Z`, before its amplitude is applied. -/
theorem second_test_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ n δ : ℝ, 0 < n → 0 < δ → ∀ D : ℝ, 0 ≤ D →
      ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      (∫ x, |φ x|) ≤ D / δ ^ 2 → (∫ x, |deriv φ x|) ≤ D / δ ^ 3 →
      |∫ x, per (fun u => F u * f u - c u) (n * x) * φ x| ≤
        C * (D / δ ^ 2) * min 1 (δ * n)⁻¹ := by
  let g (u : ℝ) := F u * f u - c u
  have hg := h.smooth_per_Ff_sub_c.continuous
  obtain ⟨A, hA, ha⟩ := periodic_abs_bound two_pi_pos.ne' (per_periodic g) hg
  obtain ⟨G, _, _, hd, B, _, hb⟩ := h.exists_primitive
  have hC := hA.trans_le (le_max_left A B)
  refine ⟨max A B, hC, ?_⟩
  intro n δ hn hδ D hD φ hφ hs h₀ h₁
  have heq := integral_deriv_dilate (g := per g) hd hg hφ hs n
  simpa only [pow_one] using abs_integral_dilate_le_min 1 hC.le
    (fun x => (ha x).trans (le_max_left _ _)) (fun x => (hb x).trans (le_max_right _ _))
    hn hδ hD (hφ.continuous.integrable_of_hasCompactSupport hs)
    (hφ.continuous_deriv_one.integrable_of_hasCompactSupport hs.deriv) h₀ h₁
    (by rw [pow_one]; exact heq)

end RealBump
end GPAM
