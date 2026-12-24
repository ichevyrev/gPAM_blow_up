module

public import GPAM.PowerFields

/-!
# Changing the base point of powers of the integrated noise

The noise coefficient transforms by the binomial theorem. The subtraction
coefficient is its derivative in the translated variable, so both transform
by the same lower triangular matrix.
-/

public section
noncomputable section

namespace GPAM.Reconstruction

private theorem binomial_shift (k : ℕ) (h z : ℝ) :
    (z + h) ^ k - z ^ k = ∑ i ∈ Finset.range k, (k.choose i : ℝ) * h ^ (k-i) * z ^ i := by
  rw [add_pow, Finset.sum_range_succ, Nat.sub_self, pow_zero, Nat.choose_self,
    Nat.cast_one, mul_one, mul_one, add_sub_cancel_right]
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem binomial_shift_deriv (k : ℕ) (h z : ℝ) :
    (k : ℝ) * (z + h) ^ (k-1) - k * z ^ (k-1) =
      ∑ i ∈ Finset.range k, (k.choose i : ℝ) * h ^ (k-i) * ((i : ℝ) * z ^ (i-1)) := by
  have ha : HasDerivAt (fun x : ℝ => (x + h) ^ k) ((k : ℝ) * (z + h) ^ (k-1)) z := by
    simpa only [Function.comp_def, mul_one] using
      (hasDerivAt_pow k (z + h)).comp z ((hasDerivAt_id' z).add_const h)
  have hb : HasDerivAt (fun x : ℝ => (x + h) ^ k - x ^ k)
      ((k : ℝ) * (z + h) ^ (k-1) - k * z ^ (k-1)) z := ha.sub (hasDerivAt_pow k z)
  rw [funext (binomial_shift k h)] at hb
  exact hb.unique (HasDerivAt.fun_sum fun i _ =>
    (hasDerivAt_pow i z).const_mul ((k.choose i : ℝ) * h ^ (k-i)))

private theorem binomial_field (k : ℕ) (h z ξ C : ℝ) :
    ((z + h) ^ k * ξ - k * (z + h) ^ (k-1) * C) -
      (z ^ k * ξ - k * z ^ (k-1) * C) =
      ∑ i ∈ Finset.range k, (k.choose i : ℝ) * h ^ (k-i) *
        (z ^ i * ξ - i * z ^ (i-1) * C) := by
  rw [sub_sub_sub_comm, ← sub_mul, ← sub_mul, binomial_shift, binomial_shift_deriv,
    Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

variable (f c : ℝ → ℝ) (n : ℕ) (T : ℝ) (Q : ℝ → ℝ → ℝ)

theorem powerField_zero : powerField f c n T Q 0 = fun _ _ => truncNoise f n T := by
  funext s y t x
  simp [powerField]

theorem powerField_one : powerField f c n T Q 1 = secondLevel f c n T Q := by
  funext s y t x
  simp [powerField, secondLevel]

theorem powerField_diagonal {k : ℕ} (hk : 2 ≤ k) (s y : ℝ) :
    powerField f c n T Q k s y s y = 0 := by
  simp [powerField, zero_pow (show k ≠ 0 by omega), zero_pow (show k - 1 ≠ 0 by omega)]

/-- Exact change of base point for every power, including zero and one. -/
theorem power_expansion (k : ℕ) (s y u v : ℝ) :
    powerField f c n T Q k s y - powerField f c n T Q k u v =
      expansion (Finset.range k) (powerCoeff Q k) (powerField f c n T Q) s y u v := by
  funext t x
  simp only [Pi.sub_apply, expansion, powerCoeff, powerField]
  rw [show Q t x - Q s y = Q t x - Q u v + (Q u v - Q s y) by ring]
  exact binomial_field k _ _ _ _

theorem power_reexpands (k : ℕ) :
    Reexpands (Finset.range k) (powerField f c n T Q k) (powerCoeff Q k)
      (powerField f c n T Q) :=
  fun s y u v _ => power_expansion f c n T Q k s y u v

end GPAM.Reconstruction
