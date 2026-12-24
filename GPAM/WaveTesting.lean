module

public import GPAM.WaveDefs

/-!
# Testing oscillating waves with a smooth amplitude

Two spatial integrations by parts give decay at scales above the wavelength.
Splitting off the amplitude at the test center lets us reuse the smooth
increment estimate for the remaining part of the amplitude.
-/

public section

open Real Filter MeasureTheory
open scoped ContDiff Topology

namespace GPAM.Six.Osc
open Negative

variable {A : Field} {p k ε : ℝ} {F : ℝ → ℝ}

private theorem wavelength_bound {x : ℝ} (hx : 0 < x) (hp : -2 ≤ p) (hp' : p < 0) :
    min 1 (x ^ 2)⁻¹ ≤ x ^ p := by
  rcases le_total x 1 with h | h
  · exact (min_le_left ..).trans (one_le_rpow_of_pos_of_le_one_of_nonpos hx h hp'.le)
  · exact (min_le_right ..).trans (by
      simpa only [Real.rpow_neg hx.le, Real.rpow_two] using rpow_le_rpow_of_exponent_le h hp)

theorem profile_bound (hF : ContDiff ℝ ∞ F) (hb : ∀ x, |F x| ≤ 1)
    (he : ∀ x, F x = -deriv (deriv F) x) (hp : -2 ≤ p) (hp' : p < 0)
    {n : ℝ} (hn : 0 < n) (k : ℝ) :
    TestBound (fun _ x => n ^ k * F (n * x)) p (2 * (2 * n ^ (k + p))) := by
  refine testBound_of_slice fun ψ hψ δ hδ y _ => ?_
  have hs := hψ.compact_testSlice hδ y
  have hc := hψ.smooth_testSlice δ y
  have hc' : ContDiff ℝ 1 (deriv (testSlice δ y ψ)) := hc.deriv'
  have ha := abs_integral_dilate_le_min 2 zero_le_one hb hb hn hδ zero_le_two
    (hc.continuous.integrable_of_hasCompactSupport hs)
    (hc'.continuous_deriv_one.integrable_of_hasCompactSupport hs.deriv.deriv)
    (hψ.integral_testSlice hδ y) (hψ.integral_deriv_deriv_testSlice hδ y)
    (integral_neg_deriv_deriv_dilate hF he hc hs n)
  simp only [mul_assoc (n ^ k), integral_const_mul, abs_mul, abs_of_pos (rpow_pos_of_pos hn k)]
  refine (mul_le_mul_of_nonneg_left (ha.trans (mul_le_mul_of_nonneg_left
    (wavelength_bound (mul_pos hδ hn) hp hp') (by positivity))) (rpow_nonneg hn.le k)).trans_eq ?_
  rw [mul_rpow hδ.le hn.le, rpow_add hn, div_eq_mul_inv]
  ring

theorem amplitude_bound {B M C : ℝ} {u : Field}
    (hB : 0 < B) (hA : DerivativeBound A B) (hb : ∀ t x, |A t x| ≤ M)
    (ht : TestBound u p C) (hu : Continuous u.uncurry) (hC : 0 ≤ C) :
    Small (fun t x => A t x * u t x) p ((8 * B + M) * C) := by
  intro φ hφ δ hδ hd s y
  have hs := testPair_sub (g := fun t x => A t x * u t x)
    (k := fun t x => A s y * u t x) (hA.continuous.mul hu) (hu.const_mul _) hφ hδ s y
  rw [eq_add_of_sub_eq hs.symm, add_mul, add_mul]
  refine (abs_add_le ..).trans (add_le_add ?_ ?_)
  · simpa only [testPair, Pi.sub_apply, sub_mul] using
      (ht.mul_increment hA hB hφ hδ hd s y).trans
        (mul_le_mul_of_nonneg_left
          (rpow_le_rpow_of_exponent_ge hδ hd (le_add_of_nonneg_left zero_le_one)) (by positivity))
  · simpa only [testPair, mul_assoc, integral_const_mul, abs_mul] using
      mul_le_mul (hb s y) (ht φ hφ δ hδ s y) (abs_nonneg _) ((abs_nonneg _).trans (hb s y))

private theorem small_profile (hF : ContDiff ℝ ∞ F) (hb : ∀ x, |F x| ≤ 1)
    (he : ∀ x, F x = -deriv (deriv F) x) (hA : BandKernel A)
    (hp : -2 ≤ p) (hp' : p < 0) (hk : k + p < 0) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Small (fun t x => (n : ℝ) ^ k * A t x * F (n * x)) p ε := by
  obtain ⟨B, hB, hd⟩ := hA.derivativeBound
  obtain ⟨M, _, hm⟩ := hA.bounded
  have ht : Tendsto (fun n : ℕ => (8 * B + M) * (2 * (2 * (n : ℝ) ^ (k + p)))) atTop (𝓝 0) := by
    simpa only [neg_neg, mul_zero, Function.comp_def, mul_assoc] using
      ((tendsto_rpow_neg_atTop (neg_pos.mpr hk)).comp tendsto_natCast_atTop_atTop).const_mul
        ((8 * B + M) * 2 * 2)
  filter_upwards [eventually_gt_atTop 0, ht.eventually (gt_mem_nhds hε)] with n hn hnε
  have hc : Continuous (fun z : ℝ × ℝ => (n : ℝ) ^ k * F (n * z.2)) :=
    (hF.continuous.comp (continuous_snd.const_mul _)).const_mul _
  have hs := amplitude_bound hB hd hm
    (profile_bound hF hb he hp hp' (Nat.cast_pos.mpr hn) k) hc (by positivity)
  intro φ hφ δ hδ hd' s y
  simpa only [mul_assoc, mul_left_comm ((n : ℝ) ^ k)] using
    (hs φ hφ δ hδ hd' s y).trans (mul_le_mul_of_nonneg_right hnε.le (rpow_nonneg hδ.le p))

/-- Uniform testing of a cosine wave with a fixed smooth amplitude. -/
theorem small_cos (hA : BandKernel A) (hp : -2 ≤ p) (hp' : p < 0)
    (hk : k + p < 0) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Small (fun t x => (n : ℝ) ^ k * A t x * cos (n * x)) p ε :=
  small_profile contDiff_cos abs_cos_le_one
    (fun x => by simp only [deriv_cos', deriv.fun_neg, Real.deriv_sin, neg_neg]) hA hp hp' hk hε

/-- Uniform testing of a sine wave with a fixed smooth amplitude. -/
theorem small_sin (hA : BandKernel A) (hp : -2 ≤ p) (hp' : p < 0)
    (hk : k + p < 0) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Small (fun t x => (n : ℝ) ^ k * A t x * sin (n * x)) p ε :=
  small_profile contDiff_sin abs_sin_le_one
    (fun x => by simp only [Real.deriv_sin, Real.deriv_cos, neg_neg]) hA hp hp' hk hε

end GPAM.Six.Osc
