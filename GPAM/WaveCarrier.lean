module

public import GPAM.WaveDefs

/-! # Smooth carriers and convergence in parabolic Hölder norms -/

@[expose] public section
noncomputable section

open Real Filter Topology
open scoped ContDiff

namespace GPAM.Six.Osc
open Negative

variable {A : Field} {a ε : ℝ}

theorem wave_band (hA : BandKernel A) (n : ℕ) : BandKernel (wave A n) :=
  ⟨(hA.smooth.div_const (n : ℝ)).mul
      (Real.contDiff_cos.comp (contDiff_const.mul contDiff_snd)),
    fun t x => by rw [wave, wave, hA.periodic t x, mul_add, cos_add_nat_mul_two_pi],
    hA.band.imp fun _ h t ht => funext fun x => by simp [wave, h t ht]⟩

private theorem cos_holder (ha : 0 < a) (ha' : a < 1) (x y : ℝ) :
    |cos x - cos y| ≤ 2 * |x - y| ^ a := by
  have hh : ParabolicHolder (fun _ x => cos x) a (2 * 1) :=
    ParabolicHolder.of_deriv ha.le ha'.le zero_le_one (fun _ => abs_cos_le_one)
      (fun _ => differentiable_const _) (fun _ => differentiable_cos)
      (fun _ _ => by simp) (fun _ x => by simpa using abs_sin_le_one x)
  simpa only [parabolicDist, sub_self, abs_zero, sqrt_zero, zero_add, mul_one]
    using hh.holder 0 x 0 y

theorem wave_bound {B : ℝ} (hA : ParabolicHolder A a B) (hB : 0 < B)
    (ha : 0 < a) (ha' : a < 1) {n : ℕ} (hn : 1 ≤ (n : ℝ)) :
    ParabolicHolder (wave A n) a (3 * B * (n : ℝ) ^ (a - 1)) := by
  have hn' := zero_lt_one.trans_le hn
  have hm := Real.one_le_rpow hn ha.le
  refine ⟨fun t x => ?_, fun t x s y => ?_⟩
  · rw [wave, abs_mul, abs_div, abs_of_pos hn', rpow_sub_one hn'.ne', ← mul_div_assoc]
    exact (mul_le_of_le_one_right (by positivity) (abs_cos_le_one _)).trans
      (div_le_div_of_nonneg_right ((hA.bound t x).trans
        ((show B ≤ 3 * B by linarith).trans (le_mul_of_one_le_right (by positivity) hm)))
        hn'.le)
  have hc := cos_holder ha ha' (n * x) (n * y)
  rw [← mul_sub, abs_mul, abs_of_pos hn', mul_rpow hn'.le (abs_nonneg _), ← mul_assoc] at hc
  have hd : |x - y| ≤ parabolicDist t x s y := le_add_of_nonneg_left (sqrt_nonneg _)
  have hd' := (abs_nonneg _).trans hd
  calc
    _ = |(A t x - A s y) * cos (n * x) + A s y * (cos (n * x) - cos (n * y))| / n := by
      rw [← abs_of_pos hn', ← abs_div, abs_of_pos hn']
      congr 1
      unfold wave
      ring
    _ ≤ (B * parabolicDist t x s y ^ a * (n : ℝ) ^ a +
          B * (2 * (n : ℝ) ^ a * parabolicDist t x s y ^ a)) / n := by
      refine div_le_div_of_nonneg_right ((abs_add_le ..).trans ?_) hn'.le
      rw [abs_mul, abs_mul]
      exact add_le_add
        (mul_le_mul (hA.holder ..) ((abs_cos_le_one _).trans hm) (abs_nonneg _) (by positivity))
        (mul_le_mul (hA.bound ..) (hc.trans (mul_le_mul_of_nonneg_left
          (rpow_le_rpow (abs_nonneg _) hd ha.le) (by positivity))) (abs_nonneg _) hB.le)
    _ = _ := by rw [rpow_sub_one hn'.ne']; ring

/-- The Hölder cost of spatial frequency n is n^a, while the amplitude is O(1/n). -/
theorem wave_holder (hA : BandKernel A) (ha : 0 < a) (ha' : a < 1) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ParabolicHolder (wave A n) a ε := by
  obtain ⟨B, hB, h⟩ := hA.derivativeBound
  obtain ⟨C, hC, hc⟩ := hA.bounded
  have h' := (h.mono (le_add_of_nonneg_right hC.le)).holder ha.le ha'.le
    (add_nonneg hB.le hC.le) (fun t x => (hc t x).trans (le_add_of_nonneg_left hB.le))
  have hm : Tendsto (fun n : ℕ => 3 * (2 * (B + C)) * (n : ℝ) ^ (a - 1)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, neg_sub, mul_zero] using
      ((tendsto_rpow_neg_atTop (sub_pos.mpr ha')).comp tendsto_natCast_atTop_atTop).const_mul
        (3 * (2 * (B + C)))
  exact ((eventually_ge_atTop (1 : ℕ)).and (hm.eventually_le_const hε)).mono
    fun _ hn => (wave_bound h' (by positivity) ha ha' (by exact_mod_cast hn.1)).mono hn.2

end GPAM.Six.Osc
