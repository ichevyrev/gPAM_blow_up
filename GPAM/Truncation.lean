module

public import GPAM.Oscillation
public import GPAM.Time
public import GPAM.Pairing

/-!
# Smooth dyadic truncations of the driver and centered product

The index `N` is the exponent of the dyadic frequency cutoff. The coefficients
of each spatial mode are extended by zero at and after the terminal time `T`.
-/

@[expose] public section
noncomputable section

open Real
open scoped ContDiff

namespace GPAM

def noiseTerm (f : ℝ → ℝ) (T : ℝ) (j : ℕ) (t x : ℝ) : ℝ :=
  modeCoeff 1 j T t * per f (2 ^ j * x)

def zTerm (F f c : ℝ → ℝ) (T : ℝ) (j : ℕ) (t x : ℝ) : ℝ :=
  modeCoeff 1 j T t ^ 2 / ((2 : ℝ) ^ j) ^ 2 *
    per (fun u => F u * f u - c u) (2 ^ j * x)

/-- The truncated driver `ξᴺ`. -/
def truncNoise (f : ℝ → ℝ) (N : ℕ) (T t x : ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc 2 N, noiseTerm f T j t x

/-- The truncated centered product `Zᴺ`. -/
def truncZ (F f c : ℝ → ℝ) (N : ℕ) (T t x : ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc 2 N, zTerm F f c T j t x

variable {F f c : ℝ → ℝ} {T t : ℝ}

theorem truncNoise_of_lt (f : ℝ → ℝ) (N : ℕ) (ht : t < T) (x : ℝ) :
    truncNoise f N T t x = driver f N (amplitude T t) (logRadius T t) x := by
  simp only [truncNoise, noiseTerm, modeCoeff_of_lt _ _ ht, pow_one, driver, wave, waves,
    logRadius, Finset.mul_sum, mul_assoc]

theorem truncNoise_of_le (f : ℝ → ℝ) (N : ℕ) (ht : T ≤ t) (x : ℝ) :
    truncNoise f N T t x = 0 := by
  simp [truncNoise, noiseTerm, modeCoeff_of_le _ _ ht]

theorem truncZ_of_le (F f c : ℝ → ℝ) (N : ℕ) (ht : T ≤ t) (x : ℝ) :
    truncZ F f c N T t x = 0 := by
  simp [truncZ, zTerm, modeCoeff_of_le _ _ ht]

namespace RealBump

variable (h : RealBump F f c)
include h

theorem truncZ_of_lt (N : ℕ) (ht : t < T) (x : ℝ) :
    truncZ F f c N T t x =
      potential F N (amplitude T t) (logRadius T t) x *
        driver f N (amplitude T t) (logRadius T t) x -
          subtraction c N (amplitude T t) (logRadius T t) x := by
  rw [h.second_level]
  simp only [truncZ, zTerm, modeCoeff_of_lt _ _ ht, pow_one, waves, logRadius, Finset.mul_sum,
    mul_pow, mul_div_assoc, mul_assoc]

theorem smooth_noiseTerm {j : ℕ} (hj : 2 ≤ j) (T : ℝ) :
    ContDiff ℝ ∞ (noiseTerm f T j).uncurry := by
  have ha := contDiff_modeCoeff (k := 1) zero_lt_one hj T
  have hf := per_smooth h.support_f h.smooth_f
  unfold Function.uncurry noiseTerm
  fun_prop

theorem smooth_zTerm {j : ℕ} (hj : 2 ≤ j) (T : ℝ) :
    ContDiff ℝ ∞ (zTerm F f c T j).uncurry := by
  have ha := contDiff_modeCoeff (k := 1) zero_lt_one hj T
  have hg := h.smooth_per_Ff_sub_c
  unfold Function.uncurry zTerm
  fun_prop

theorem smooth_truncNoise (N : ℕ) (T : ℝ) :
    ContDiff ℝ ∞ (truncNoise f N T).uncurry :=
  ContDiff.sum fun _ hj => h.smooth_noiseTerm (Finset.mem_Icc.mp hj).1 T

theorem smooth_truncZ (N : ℕ) (T : ℝ) :
    ContDiff ℝ ∞ (truncZ F f c N T).uncurry :=
  ContDiff.sum fun _ hj => h.smooth_zTerm (Finset.mem_Icc.mp hj).1 T

/-- Below explosion the truncations eventually agree with the locally finite data. -/
theorem truncations_eq {N : ℕ} (ht : t < T) (hN : logRadius T t ≤ N) (x : ℝ) :
    truncNoise f N T t x = noise f T t x ∧
    truncZ F f c N T t x = spatialPotential F T t x * noise f T t x - counterterm c T t x := by
  obtain ⟨hξ, hW, hC⟩ := data_eq hN F f c
  rw [truncNoise_of_lt _ _ ht, h.truncZ_of_lt N ht, hξ, hW, hC]
  exact ⟨rfl, rfl⟩

end RealBump
end GPAM
