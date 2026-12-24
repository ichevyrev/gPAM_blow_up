module

public import GPAM.Periodic
public import GPAM.Weights
public import GPAM.Normalization

/-! The finite spatial sums in (4)–(6). The cutoff N is a dyadic exponent.
All identities hold at each time with logarithmic radius y and amplitude a. -/

@[expose] public section

noncomputable section
namespace GPAM

open Real Set MeasureTheory

/-- A sum of dilated periodic functions with spatially constant coefficients. -/
def waves (N : ℕ) (p : ℕ → ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc 2 N, p j * per f (2 ^ j * x)

theorem waves_periodic (N : ℕ) (p : ℕ → ℝ) (f : ℝ → ℝ) :
    Function.Periodic (waves N p f) (2 * π) := by
  intro x
  unfold waves
  refine Finset.sum_congr rfl fun j _ => ?_
  have h := (per_periodic f).nsmul (2 ^ j) (2 ^ j * x)
  rw [nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at h
  rw [mul_add, h]

theorem waves_mul {f g : ℝ → ℝ} (hf : tsupport f ⊆ arc) (hg : tsupport g ⊆ arc)
    {p q : ℕ → ℝ} {y : ℝ} (hp : ∀ i, p i ≠ 0 → weight i y ≠ 0)
    (hq : ∀ j, q j ≠ 0 → weight j y ≠ 0) (N : ℕ) (x : ℝ) :
    waves N p f x * waves N q g x =
      waves N (fun j => p j * q j) (fun u => f u * g u) x := by
  unfold waves
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.sum_eq_single_of_mem i hi]
  · unfold per
    ring
  intro j _ hne
  by_cases pi : p i = 0
  · rw [pi, zero_mul, zero_mul]
  by_cases qj : q j = 0
  · rw [qj, zero_mul, mul_zero]
  rw [mul_mul_mul_comm]
  apply mul_eq_zero_of_right
  rcases hne.lt_or_gt with h | h
  · rw [weight_adjacent (hq j qj) (hp i pi) h, pow_succ', mul_assoc, mul_comm]
    exact per_double_zero hg hf _
  · rw [weight_adjacent (hp i pi) (hq j qj) h, pow_succ', mul_assoc]
    exact per_double_zero hf hg _

theorem integral_waves {f : ℝ → ℝ} (hf : Continuous (per f))
    (N : ℕ) (p : ℕ → ℝ) :
    (∫ x in (0 : ℝ)..2 * π, waves N p f x) =
      (∑ j ∈ Finset.Icc 2 N, p j) * ∫ x in (0 : ℝ)..2 * π, per f x := by
  unfold waves
  rw [intervalIntegral.integral_finsetSum, Finset.sum_mul]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [intervalIntegral.integral_const_mul]
    have h := integral_frequency _ hf (per_periodic f) (2 ^ j) (by positivity)
    rw [Nat.cast_pow, Nat.cast_ofNat] at h
    rw [h]
  · intro j _
    exact (continuous_const.mul (hf.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _

/-- The spatial oscillation b of §2.1. -/
def wave (f : ℝ → ℝ) (N : ℕ) (y x : ℝ) : ℝ :=
  waves N (fun j => weight j y) f x

def potential (F : ℝ → ℝ) (N : ℕ) (a y x : ℝ) : ℝ :=
  a * waves N (fun j => weight j y / ((2 : ℝ) ^ j) ^ 2) F x

def driver (f : ℝ → ℝ) (N : ℕ) (a y x : ℝ) : ℝ := a * wave f N y x

def subtraction (c : ℝ → ℝ) (N : ℕ) (a y x : ℝ) : ℝ :=
  a ^ 2 * waves N (fun j => weight j y ^ 2 / ((2 : ℝ) ^ j) ^ 2) c x

namespace RealBump

variable {F f c : ℝ → ℝ} (h : RealBump F f c)
include h

theorem wave_sq (N : ℕ) (y x : ℝ) :
    wave f N y x ^ 2 =
      waves N (fun j => weight j y ^ 2) (fun u => f u ^ 2) x := by
  simp only [wave, sq]
  exact waves_mul h.support_f h.support_f (y := y) (fun _ a => a) (fun _ a => a) N x

theorem integral_wave (N : ℕ) (y : ℝ) :
    (∫ x in (0 : ℝ)..2 * π, wave f N y x) = 0 := by
  rw [show wave f N y = waves N (fun j => weight j y) f from rfl,
    integral_waves (per_smooth h.support_f h.smooth_f).continuous,
    intervalIntegral.integral_congr (per_eqOn h.support_f), h.integral_f, mul_zero]

theorem integral_wave_sq {N : ℕ} {y : ℝ} (hy : 2 ≤ y) (hN : y ≤ N) :
    (∫ x in (0 : ℝ)..2 * π, wave f N y x ^ 2) = 2 * π := by
  have hc : Continuous (per (fun u => f u ^ 2)) :=
    (per_smooth h.support_f h.smooth_f).continuous.pow 2
  simp_rw [h.wave_sq]
  rw [integral_waves hc, sum_weight_sq hy hN, one_mul]
  refine (intervalIntegral.integral_congr ?_).trans h.integral_f_sq
  intro x hx
  exact congrArg (· ^ 2) (per_eqOn h.support_f hx)

theorem subtraction_mul_wave (N : ℕ) (a y x : ℝ) :
    subtraction c N a y x * wave f N y x = 0 := by
  unfold subtraction wave
  rw [mul_assoc, waves_mul h.support_c h.support_f (y := y) _ (fun _ a => a)]
  · apply mul_eq_zero_of_right
    apply Finset.sum_eq_zero
    intro j _
    apply mul_eq_zero_of_right
    unfold per
    by_contra hn
    obtain ⟨hl, hr⟩ := mul_ne_zero_iff.mp hn
    exact Set.disjoint_left.mp h.disjoint_f_c (subset_tsupport _ hr) (subset_tsupport _ hl)
  intro j hj hw
  simp [hw] at hj

theorem second_level (N : ℕ) (a y x : ℝ) :
    potential F N a y x * driver f N a y x - subtraction c N a y x =
    a ^ 2 * waves N (fun j => weight j y ^ 2 / ((2 : ℝ) ^ j) ^ 2)
      (fun u => F u * f u - c u) x := by
  unfold potential driver subtraction wave
  rw [mul_mul_mul_comm, ← sq, waves_mul h.support_F h.support_f (y := y) _ (fun _ a => a),
    ← mul_sub]
  · congr 1
    unfold waves
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold per
    ring
  intro j hj hw
  simp [hw] at hj

theorem integral_second_level (N : ℕ) (a y : ℝ) :
    (∫ x in (0 : ℝ)..2 * π,
      potential F N a y x * driver f N a y x - subtraction c N a y x) = 0 := by
  have hc : Continuous (per (fun u => F u * f u - c u)) :=
    ((per_smooth h.support_F h.smooth_F).continuous.mul
      (per_smooth h.support_f h.smooth_f).continuous).sub
        (per_smooth h.support_c h.smooth_c).continuous
  have hi : (∫ u in (0 : ℝ)..2 * π, per (fun t => F t * f t - c t) u) = 0 := by
    refine (intervalIntegral.integral_congr ?_).trans h.integral_Ff_sub_c
    intro x hx
    change per F x * per f x - per c x = _
    rw [per_eqOn h.support_F hx, per_eqOn h.support_f hx, per_eqOn h.support_c hx]
  simp_rw [h.second_level]
  rw [intervalIntegral.integral_const_mul, integral_waves hc, hi, mul_zero, mul_zero]

end RealBump
end GPAM
