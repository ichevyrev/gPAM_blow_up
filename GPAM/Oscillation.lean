module

public import GPAM.Profile
public import GPAM.Potential
public import GPAM.Waves

/-! Locally finite data on the whole pre-explosion interval.
The ceiling is just a bound for a finite sum. Increasing the cutoff leaves
the data unchanged, even across a dyadic switching time. -/

@[expose] public section
noncomputable section

open Real Filter Topology Set

namespace GPAM

def logRadius (T t : ℝ) : ℝ := Real.logb 2 (radius T t)

def oscillation (f : ℝ → ℝ) (T t : ℝ) : ℝ → ℝ :=
  wave f ⌈logRadius T t⌉₊ (logRadius T t)

def noise (f : ℝ → ℝ) (T t x : ℝ) : ℝ :=
  amplitude T t * oscillation f T t x

def spatialPotential (F : ℝ → ℝ) (T t : ℝ) : ℝ → ℝ :=
  potential F ⌈logRadius T t⌉₊ (amplitude T t) (logRadius T t)

def counterterm (c : ℝ → ℝ) (T t : ℝ) : ℝ → ℝ :=
  subtraction c ⌈logRadius T t⌉₊ (amplitude T t) (logRadius T t)

theorem waves_stable {N : ℕ} {y : ℝ} (hN : y ≤ N) (p : ℕ → ℝ)
    (hp : ∀ j, weight j y = 0 → p j = 0) (f : ℝ → ℝ) :
    waves ⌈y⌉₊ p f = waves N p f := by
  ext x
  apply Finset.sum_subset
  · exact Finset.Icc_subset_Icc le_rfl (Nat.ceil_le.mpr hN)
  intro j hj hj'
  have hjn : ⌈y⌉₊ < j :=
    lt_of_not_ge (fun h => hj' (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, h⟩))
  rw [hp j (weight_eq_zero_of_lt (Nat.le_ceil y) hjn), zero_mul]

theorem oscillation_eq {N : ℕ} {T t : ℝ} (hN : logRadius T t ≤ N) (f : ℝ → ℝ) :
    oscillation f T t = wave f N (logRadius T t) :=
  waves_stable hN _ (fun _ h => h) f

theorem data_eq {N : ℕ} {T t : ℝ} (hN : logRadius T t ≤ N) (F f c : ℝ → ℝ) :
    noise f T t = driver f N (amplitude T t) (logRadius T t) ∧
    spatialPotential F T t = potential F N (amplitude T t) (logRadius T t) ∧
    counterterm c T t = subtraction c N (amplitude T t) (logRadius T t) := by
  refine ⟨funext fun x => ?_, funext fun x => ?_, funext fun x => ?_⟩
  · rw [noise, oscillation_eq hN, driver]
  · unfold spatialPotential potential
    rw [waves_stable hN _ (fun j hj => by rw [hj, zero_div])]
  · unfold counterterm subtraction
    rw [waves_stable hN _ (fun j hj => by simp [hj])]

theorem logRadius_eq (T t : ℝ) :
    logRadius T t = (T - t)⁻¹ / Real.log 2 := by
  rw [logRadius, Real.logb, radius, Real.log_exp]

theorem past_cutoff {T t : ℝ} (ht : t < T) :
    ∃ N : ℕ, ∀ s ≤ t, logRadius T s ≤ N := by
  refine ⟨⌈logRadius T t⌉₊, fun s hs => le_trans ?_ (Nat.le_ceil _)⟩
  rw [logRadius_eq, logRadius_eq]
  exact div_le_div_of_nonneg_right
    (by simpa only [one_div] using
      one_div_le_one_div_of_le (sub_pos.mpr ht) (sub_le_sub_left hs T))
    (log_nonneg (by norm_num))

theorem logRadius_ge_two {T t : ℝ} (hr : 4 ≤ radius T t) : 2 ≤ logRadius T t := by
  rw [logRadius, le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) (radius_pos _ _)]
  norm_num
  exact hr

theorem oscillation_periodic (f : ℝ → ℝ) (T t : ℝ) :
    Function.Periodic (oscillation f T t) (2 * π) := waves_periodic _ _ _

namespace RealBump

variable {F f c : ℝ → ℝ} (h : RealBump F f c)
include h

theorem counterterm_mul_oscillation (T t x : ℝ) :
    counterterm c T t x * oscillation f T t x = 0 :=
  h.subtraction_mul_wave _ _ _ x

theorem oscillation_mean (T t : ℝ) :
    (∫ x in (0 : ℝ)..2 * π, oscillation f T t x) = 0 := h.integral_wave _ _

theorem oscillation_energy {T t : ℝ} (hr : 4 ≤ radius T t) :
    (∫ x in (0 : ℝ)..2 * π, oscillation f T t x ^ 2) = 2 * π :=
  h.integral_wave_sq (logRadius_ge_two hr) (Nat.le_ceil _)

theorem noise_eq (T t x : ℝ) :
    noise f T t x = -deriv (deriv (spatialPotential F T t)) x :=
  h.driver_eq (fun j => weight j (logRadius T t)) (amplitude T t)
    (Finset.Icc 2 ⌈logRadius T t⌉₊) x

theorem renormalised_mean (T t : ℝ) :
    (∫ x in (0 : ℝ)..2 * π,
      spatialPotential F T t x * noise f T t x - counterterm c T t x) = 0 :=
  h.integral_second_level _ _ _

end RealBump

end GPAM
