module

public import GPAM.WaveCarrier
public import GPAM.WaveBasic
public import GPAM.WaveTesting

/-! # The heat operator on oscillatory carriers -/

@[expose] public section
noncomputable section

open Real Filter Topology
open scoped ContDiff

namespace GPAM.Six.Osc
open Negative

variable {A : Field} {p ε : ℝ}

/-- Differentiating twice, one cross term comes from each spatial derivative. -/
theorem wave_heat (hA : BandKernel A) {n : ℕ} (hn : 0 < (n : ℝ)) (t x : ℝ) :
    scalarHeat (wave A n) t x =
      n * A t x * cos (n * x) + 2 * kernelDx A t x * sin (n * x) +
        scalarHeat A t x / n * cos (n * x) := by
  have hc (y : ℝ) : HasDerivAt (fun z : ℝ => (n : ℝ) * z) (n : ℝ) y := by
    simpa using (hasDerivAt_id' y).const_mul (n : ℝ)
  have ha (y : ℝ) := ((hA.space t).differentiable (by simp) y).hasDerivAt
  have hx : deriv (wave A n t) = fun y =>
      deriv (A t) y / n * cos (n * y) + A t y / n * (-sin (n * y) * n) :=
    funext fun y => (((ha y).div_const (n : ℝ)).fun_mul (hc y).cos).deriv
  have ha' : HasDerivAt (deriv (A t)) (deriv (deriv (A t)) x) x :=
    ((hA.dx.space t).differentiable (by simp) x).hasDerivAt
  have hxx := ((ha'.div_const (n : ℝ)).fun_mul (hc x).cos).fun_add
    (((ha x).div_const (n : ℝ)).fun_mul ((hc x).sin.neg.mul_const (n : ℝ)))
  have ht : deriv (fun s => wave A n s x) t =
      deriv (fun s => A s x) t / n * cos (n * x) :=
    ((((hA.time x).differentiable (by simp) t).hasDerivAt.div_const (n : ℝ)).mul_const _).deriv
  simp only [Pi.neg_apply] at hxx
  rw [scalarHeat, kernelDx, ht, hx, hxx.deriv, scalarHeat]
  field_simp
  ring

theorem cos_continuous (hA : BandKernel A) (n : ℕ) (k : ℝ) :
    Continuous (fun z : ℝ × ℝ => (n : ℝ) ^ k * A z.1 z.2 * cos (n * z.2)) :=
  (hA.smooth.continuous.const_mul _).mul (continuous_cos.comp (continuous_snd.const_mul _))

private theorem weighted_heat {k : ℝ} (hA : BandKernel A)
    (hp : -2 ≤ p) (hp' : p < 0) (hk : k + 1 + p < 0) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Small (fun t x => (n : ℝ) ^ k * scalarHeat (wave A n) t x) p ε := by
  have he : 0 < ε / 3 := by positivity
  filter_upwards [eventually_gt_atTop 0, small_cos hA hp hp' hk he,
    small_sin (hA.dx.const_mul 2) hp hp' (show k + p < 0 by linarith) he,
    small_cos hA.heat hp hp' (show k - 1 + p < 0 by linarith) he] with n hn h₁ h₂ h₃
  have hs : Continuous (fun z : ℝ × ℝ =>
      (n : ℝ) ^ k * (2 * kernelDx A z.1 z.2) * sin (n * z.2)) :=
    ((hA.dx.const_mul 2).smooth.continuous.const_mul _).mul
      (continuous_sin.comp (continuous_snd.const_mul _))
  have hc := cos_continuous hA n (k + 1)
  have hm := (h₁.add (by exact hc) (by exact hs) h₂).add (by exact hc.add hs)
    (by exact cos_continuous hA.heat n (k - 1)) h₃
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  convert hm.mono (show ε / 3 + ε / 3 + ε / 3 ≤ ε by linarith) using 1
  simp only [Pi.add_def, wave_heat hA hn', rpow_add_one hn'.ne', rpow_sub_one hn'.ne',
    mul_add, div_eq_mul_inv, mul_assoc, mul_left_comm]

theorem small_heat (hA : BandKernel A) (hp : 1 < p) (hp' : p < 4/3) (hε : 0 < ε) :
    ∀ᶠ n in atTop, Small (scalarHeat (wave A n)) (-p) ε := by
  simpa only [Real.rpow_zero, one_mul] using
    weighted_heat (k := 0) (p := -p) hA (by linarith) (by linarith) (by linarith) hε

theorem small_scaled_heat (hA : BandKernel A) (hp : 1 < p) (hp' : p < 4/3) (hε : 0 < ε) :
    ∀ᶠ n in atTop, Small (fun t x => scalarHeat (wave A n) t x / (n : ℝ)) (2-2*p) ε := by
  simpa only [Real.rpow_neg_one, div_eq_mul_inv, mul_comm] using
    weighted_heat (k := -1) (p := 2-2*p) hA (by linarith) (by linarith) (by linarith) hε

/-- The non-leading terms of L v remain uniformly bounded. -/
def lower (A : Field) (n : ℕ) (t x : ℝ) :=
  2 * kernelDx A t x * sin (n * x) + wave (scalarHeat A) n t x

theorem lower_continuous (hA : BandKernel A) (n : ℕ) :
    Continuous (lower A n).uncurry :=
  ((hA.dx.const_mul 2).smooth.continuous.mul
    (continuous_sin.comp (continuous_snd.const_mul (n : ℝ)))).add
      (wave_band hA.heat n).smooth.continuous

theorem lower_bound (hA : BandKernel A) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n in atTop, ∀ t x, |lower A n t x| ≤ B := by
  obtain ⟨B,hB,hb⟩ := (hA.dx.const_mul 2).bounded
  refine ⟨B + 1, by positivity, ?_⟩
  exact (wave_holder (a := 1/2) hA.heat (by norm_num) (by norm_num) zero_lt_one).mono
    fun _ h t x => (abs_add_le ..).trans (add_le_add
      ((abs_mul _ _).le.trans
        ((mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)).trans (hb t x)))
      (h.bound t x))

/-- Subtracting A²/2 leaves the second harmonic and a uniformly small error. -/
theorem small_square (hA : BandKernel A) (hp : 1 < p) (hp' : p < 4/3) (hε : 0 < ε) :
    ∀ᶠ n in atTop, Small (fun t x =>
      wave A n t x * scalarHeat (wave A n) t x - (A t x)^2/2) (2-2*p) ε := by
  obtain ⟨B,hB,hb⟩ := lower_bound hA
  have h₂ : Tendsto (fun n : ℕ => 2 * n) atTop atTop :=
    tendsto_atTop_mono (fun _ => by simp only [id_eq]; omega) tendsto_id
  have hs := (hA.mul hA).const_mul (1/2)
  filter_upwards [eventually_gt_atTop 0, hb,
    wave_holder (a := 1/2) (ε := ε / 8 / B) hA (by norm_num) (by norm_num) (by positivity),
    h₂.eventually (small_cos (p := 2-2*p) (k := 0) hs (by linarith) (by linarith)
      (by linarith) (half_pos hε))] with n hn hl hw hc
  have he : Small (wave A n * lower A n) (2-2*p) (4 * (ε / 8)) :=
    Small.of_bound (by linarith) (by positivity) fun t x => (abs_mul _ _).le.trans
      ((mul_le_mul (hw.bound t x) (hl t x) (abs_nonneg _) (by positivity)).trans_eq
        (div_mul_cancel₀ _ hB.ne'))
  have hm := Small.add (by exact cos_continuous hs (2*n) 0)
    (by exact (wave_band hA n).smooth.continuous.mul (lower_continuous hA n)) hc he
  convert hm.mono (show ε / 2 + 4 * (ε / 8) ≤ ε by linarith) using 1
  funext t x
  rw [wave_heat hA (Nat.cast_pos.mpr hn)]
  simp only [Pi.add_apply, Pi.mul_apply, lower, wave, Real.rpow_zero, Nat.cast_mul,
    Nat.cast_ofNat, mul_assoc (2 : ℝ), cos_two_mul]
  field_simp
  ring

end GPAM.Six.Osc
