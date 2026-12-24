module

public import GPAM.Modes
public import GPAM.Response

/-! A single dyadic layer of the heat correction.
The index k counts spatial derivatives. Each Fourier mode is solved by
the causal time integral; the series can then be differentiated termwise. -/

@[expose] public section
noncomputable section

open Real Filter Topology Set
open scoped ContDiff

namespace GPAM

def mode (f a : ℝ → ℝ) (j k : ℕ) (m : ℤ) (t x : ℝ) : ℂ :=
  coeff (shape f) m * (decayResponse a (freq j m) t : ℂ) *
    direction (freq j m * x) * ((freq j m : ℂ) * Complex.I) ^ k

def layer (f a : ℝ → ℝ) (j k : ℕ) (t x : ℝ) : ℂ :=
  ∑' m, mode f a j k m t x

variable {F f c a : ℝ → ℝ} {j : ℕ}

theorem layer_periodic (f a : ℝ → ℝ) (j k : ℕ) (t : ℝ) :
    Function.Periodic (layer f a j k t) (2 * π) := by
  intro x
  unfold layer mode
  exact tsum_congr fun m => by rw [show direction (freq j m * (x + 2 * π)) =
    direction (freq j m * x) from mode_periodic j m x]

theorem layer_zero_past {t : ℝ} (ha : ∀ s ≤ t, a s = 0)
    (f : ℝ → ℝ) (j k : ℕ) (x : ℝ) : layer f a j k t x = 0 := by
  simp only [layer, mode, decayResponse_eq_zero_of_past _ ha, Complex.ofReal_zero,
    mul_zero, zero_mul, tsum_zero]

theorem mode_space (f a : ℝ → ℝ) (j k : ℕ) (m : ℤ) (t x : ℝ) :
    HasDerivAt (mode f a j k m t) (mode f a j (k + 1) m t x) x := by
  unfold mode
  convert ((deriv_mode (freq j m) x).const_mul
    (coeff (shape f) m * (decayResponse a (freq j m) t : ℂ))).mul_const
      (((freq j m : ℂ) * Complex.I) ^ k) using 1
  ring

theorem mode_time (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a)
    (hj : 2 ≤ j) (f : ℝ → ℝ) (k : ℕ) (m : ℤ) (t x : ℝ) :
    HasDerivAt (fun s => mode f a j k m s x) (mode f (deriv a) j k m t x) t := by
  have h := hasDerivAt_decayResponse_deriv ha hc (freq_ne_zero hj m) t
  exact (((h.ofReal_comp).const_mul (coeff (shape f) m)).mul_const
    (direction (freq j m * x))).mul_const _

theorem mode_norm (f a : ℝ → ℝ) (j k : ℕ) (m : ℤ) (t x : ℝ) :
    ‖mode f a j k m t x‖ =
      ‖coeff (shape f) m‖ * |freq j m| ^ k * |decayResponse a (freq j m) t| := by
  simp only [mode, norm_mul, norm_direction, Complex.norm_real, Real.norm_eq_abs,
    norm_pow, Complex.norm_I, mul_one]
  ring

theorem mode_bound (h : RealBump F f c) (hj : 2 ≤ j) {M : ℝ} (hM : ∀ s, |a s| ≤ M)
    (k : ℕ) (m : ℤ) (t x : ℝ) :
    ‖mode f a j k m t x‖ ≤ (4 * (M / ((2 : ℝ) ^ j)^2) * (2 * 2 ^ j) ^ k) *
      (|(m : ℝ)| ^ k * ‖coeff (shape f) m‖) := by
  rw [mode_norm]
  by_cases hm : m = 0
  · simp [hm, h.shape_zero]
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM t)
  have hl := pow_le_pow_left₀ (by positivity) (freq_abs_lower hj hm) 2
  rw [sq_abs] at hl
  have hd : |decayResponse a (freq j m) t| ≤ 4 * (M / ((2 : ℝ) ^ j)^2) := by
    refine (abs_decayResponse_le (freq_ne_zero hj m) hM t).trans
      ((div_le_div_of_nonneg_left hM0 (by positivity) hl).trans_eq ?_)
    ring
  have hu := pow_le_pow_left₀ (abs_nonneg _) (freq_abs_upper j hm) k
  apply (mul_le_mul (mul_le_mul_of_nonneg_left hu (norm_nonneg _)) hd
    (abs_nonneg _) (by positivity)).trans_eq
  simp only [mul_pow]
  ring

theorem layer_majorant (h : RealBump F f c) (hj : 2 ≤ j) (ha : Continuous a)
    (hc : HasCompactSupport a) (k : ℕ) :
    ∃ b : ℤ → ℝ, Summable b ∧ ∀ m t x, ‖mode f a j k m t x‖ ≤ b m := by
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuous ha
  have hM' : ∀ s, |a s| ≤ M := by simpa only [Real.norm_eq_abs] using hM
  exact ⟨_, (coeff_moment h.shape_smooth (shape_periodic f) k).mul_left _,
    mode_bound h hj hM' k⟩

theorem mode_summable (h : RealBump F f c) (hj : 2 ≤ j) (ha : Continuous a)
    (hc : HasCompactSupport a) (k : ℕ) (t x : ℝ) :
    Summable fun m => mode f a j k m t x := by
  obtain ⟨_, hsum, hle⟩ := layer_majorant h hj ha hc k
  exact Summable.of_norm_bounded hsum (fun m => hle m t x)

theorem layer_space (h : RealBump F f c) (hj : 2 ≤ j) (ha : Continuous a)
    (hc : HasCompactSupport a) (k : ℕ) (t x : ℝ) :
    HasDerivAt (layer f a j k t) (layer f a j (k + 1) t x) x := by
  obtain ⟨_, hsum, hle⟩ := layer_majorant h hj ha hc (k + 1)
  exact hasDerivAt_tsum hsum (fun m => mode_space f a j k m t)
    (fun m => hle m t) (mode_summable h hj ha hc k t x) x

theorem layer_time (h : RealBump F f c) (hj : 2 ≤ j) (ha : ContDiff ℝ ∞ a)
    (hc : HasCompactSupport a) (k : ℕ) (t x : ℝ) :
    HasDerivAt (fun s => layer f a j k s x) (layer f (deriv a) j k t x) t := by
  obtain ⟨_, hsum, hle⟩ := layer_majorant h hj
    (contDiff_infty_iff_deriv.mp ha).2.continuous hc.deriv k
  exact hasDerivAt_tsum hsum (fun m s => mode_time ha hc hj f k m s x)
    (fun m s => hle m s x) (mode_summable h hj ha.continuous hc k t x) t

theorem layer_estimate (h : RealBump F f c) (hj : 2 ≤ j) {M : ℝ} (hM : ∀ s, |a s| ≤ M)
    (k : ℕ) (t x : ℝ) :
    ‖layer f a j k t x‖ ≤ 4 * (M / ((2 : ℝ)^j)^2) * (2 * 2 ^ j) ^ k *
      ∑' m : ℤ, |(m : ℝ)| ^ k * ‖coeff (shape f) m‖ := by
  have hs := (coeff_moment h.shape_smooth (shape_periodic f) k).mul_left
    (4 * (M / ((2 : ℝ)^j)^2) * (2 * 2 ^ j) ^ k)
  rw [← tsum_mul_left]
  exact (Summable.of_norm_bounded hs (fun m => mode_bound h hj hM k m t x)).hasSum.norm_le_of_bounded
    hs.hasSum (fun m => mode_bound h hj hM k m t x)

theorem heat_layer (h : RealBump F f c) (hj : 2 ≤ j) (ha : ContDiff ℝ ∞ a)
    (hc : HasCompactSupport a) (t x : ℝ) :
    heat (layer f a j 0) t x = a t • ((per f (2 ^ j * x) ^ 2 - 1 : ℝ) • direction x) := by
  rw [heat, (layer_time h hj ha hc 0 t x).deriv,
    show deriv (layer f a j 0 t) = layer f a j 1 t from
      funext fun y => (layer_space h hj ha.continuous hc 0 t y).deriv,
    (layer_space h hj ha.continuous hc 1 t x).deriv]
  have hs := (mode_summable h hj (contDiff_infty_iff_deriv.mp ha).2.continuous hc.deriv
    0 t x).hasSum.sub (mode_summable h hj ha.continuous hc 2 t x).hasSum
  refine hs.unique ?_
  convert (forcing_fourier h j x).const_smul (a t) using 1
  funext m
  simp only [mode, pow_zero, mul_one,
    decayResponse_deriv_eq ha hc (freq_ne_zero hj m), Complex.ofReal_sub,
    Complex.ofReal_mul, Complex.ofReal_pow, Complex.real_smul, mul_pow, Complex.I_sq]
  ring

end GPAM
