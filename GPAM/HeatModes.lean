module

public import GPAM.Modes
public import GPAM.Response
public import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# The scalar heat potential on the circle

For a single potential a(t)F(nx), write Q = W + Y. On a nonzero
frequency k, Y has multiplier −Hₖa'. At frequency zero it is −a, so
the zero mode of Q vanishes. This treats the full causal heat operator.
-/

@[expose] public section
noncomputable section

open Real Filter Set Topology
open scoped ContDiff

namespace GPAM.Heat

def adjustment (a : ℝ → ℝ) (k t : ℝ) : ℝ :=
  if k = 0 then -a t else -decayResponse (deriv a) k t

variable {a : ℝ → ℝ} {M k : ℝ}

theorem adjustment_deriv (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a) (k t : ℝ) :
    HasDerivAt (adjustment a k) (adjustment (deriv a) k t) t := by
  unfold adjustment
  by_cases hk : k = 0
  · simp only [ite_eq_left hk]
    exact ((contDiff_infty_iff_deriv.mp ha).1 t).hasDerivAt.neg
  simp only [ite_eq_right hk]
  exact (hasDerivAt_decayResponse_deriv (contDiff_infty_iff_deriv.mp ha).2 hc.deriv hk t).neg

theorem adjustment_heat (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a) (k t : ℝ) :
    adjustment (deriv a) k t + k^2 * adjustment a k t = -deriv a t := by
  by_cases hk : k = 0
  · simp [adjustment, hk]
  simp only [adjustment, ite_eq_right hk, decayResponse_deriv_eq
    (contDiff_infty_iff_deriv.mp ha).2 hc.deriv hk t]
  ring

theorem adjustment_bound (h₀ : ∀ s, |a s| ≤ M) (h₁ : ∀ s, |deriv a s| ≤ M)
    (hk : k = 0 ∨ 1 ≤ |k|) {l : ℕ} (hl : l ≤ 2) (t : ℝ) :
    |adjustment a k t| * |k|^l ≤ M := by
  have hm := (abs_nonneg _).trans (h₀ t)
  rcases hk with hk | hk
  · subst k
    simp only [adjustment, ite_true, abs_neg, abs_zero]
    exact (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (by simp) zero_le_one)).trans (h₀ t)
  have hn := abs_pos.mp (lt_of_lt_of_le zero_lt_one hk)
  rw [adjustment, ite_eq_right hn, abs_neg]
  refine (mul_le_mul (abs_decayResponse_le hn h₁ t) (pow_le_pow_right₀ hk hl)
    (by positivity) (by positivity)).trans_eq ?_
  rw [sq_abs, div_mul_cancel₀ _ (pow_ne_zero _ hn)]

def spatial (d : ℂ) (k : ℝ) (l : ℕ) (x : ℝ) : ℝ :=
  (d * direction (k * x) * ((k : ℂ) * Complex.I)^l).re

theorem spatial_deriv (d : ℂ) (k : ℝ) (l : ℕ) (x : ℝ) :
    HasDerivAt (spatial d k l) (spatial d k (l+1) x) x := by
  have hd := ((deriv_mode k x).const_mul d).mul_const (((k : ℂ) * Complex.I)^l)
  convert Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hd using 1
  · rfl
  change _ = Complex.re _
  unfold spatial
  congr 1
  ring

theorem spatial_bound (d : ℂ) (k : ℝ) (l : ℕ) (x : ℝ) :
    |spatial d k l x| ≤ ‖d‖ * |k| ^ l := by
  refine (Complex.abs_re_le_norm _).trans_eq ?_
  simp only [norm_mul, norm_direction, norm_pow, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs]

theorem spatial_second (d : ℂ) (k x : ℝ) : spatial d k 2 x = -(k^2) * spatial d k 0 x := by
  simp [spatial, mul_pow, Complex.I_sq, ← Complex.ofReal_pow]
  ring

def base (F : ℝ → ℝ) (x : ℝ) : ℂ := per F x

def frequency (j : ℕ) (m : ℤ) : ℝ := m * (2 : ℝ)^j

theorem frequency_bound (j : ℕ) (m : ℤ) :
    frequency j m = 0 ∨ 1 ≤ |frequency j m| := by
  by_cases hm : m = 0
  · simp [hm, frequency]
  right
  rw [frequency, abs_mul]
  have h : 1 ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm
  rw [abs_of_pos (by positivity : 0 < (2 : ℝ)^j)]
  exact one_le_mul_of_one_le_of_one_le h (one_le_pow₀ (by norm_num))

def term (F a : ℝ → ℝ) (j l : ℕ) (m : ℤ) (t x : ℝ) : ℝ :=
  adjustment a (frequency j m) t * spatial (coeff (base F) m) (frequency j m) l x

theorem term_bound (F : ℝ → ℝ) (h₀ : ∀ s, |a s| ≤ M) (h₁ : ∀ s, |deriv a s| ≤ M)
    {l : ℕ} (hl : l ≤ 2) (j : ℕ) (m : ℤ) (t x : ℝ) :
    ‖term F a j l m t x‖ ≤ M * ‖coeff (base F) m‖ := by
  rw [term, Real.norm_eq_abs, abs_mul]
  apply (mul_le_mul_of_nonneg_left (spatial_bound ..) (abs_nonneg _)).trans
  rw [mul_comm ‖_‖, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (adjustment_bound h₀ h₁ (frequency_bound j m) hl t)
    (norm_nonneg _)

end GPAM.Heat
