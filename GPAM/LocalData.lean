module

public import GPAM.Truncation

/-!
# Agreement of the smooth truncations before explosion

The same dyadic truncation is used for all four fields in §§2–3. The finite
spatial potential and counterterm use the time coefficients extended by zero,
so the spatial equation and centered product identity hold at every time.
On any past interval ending strictly before the explosion, all sufficiently
large truncations agree with the untruncated data simultaneously.
-/

@[expose] public section

noncomputable section

open Real Filter
open scoped ContDiff Topology

namespace GPAM

/-- Truncation of the spatial potential `W`. -/
def truncPotential (F : ℝ → ℝ) (N : ℕ) (T t : ℝ) : ℝ → ℝ :=
  waves N (fun j ↦ modeCoeff 1 j T t / ((2 : ℝ) ^ j) ^ 2) F

/-- Truncation of the deterministic subtraction `C`. -/
def truncCounterterm (c : ℝ → ℝ) (N : ℕ) (T t : ℝ) : ℝ → ℝ :=
  waves N (fun j ↦ modeCoeff 1 j T t ^ 2 / ((2 : ℝ) ^ j) ^ 2) c

variable {F f c : ℝ → ℝ} {T t : ℝ}

theorem truncPotential_of_lt (F : ℝ → ℝ) (N : ℕ) (ht : t < T) (x : ℝ) :
    truncPotential F N T t x = potential F N (amplitude T t) (logRadius T t) x := by
  simp only [truncPotential, potential, waves, modeCoeff_of_lt _ _ ht,
    pow_one, logRadius, Finset.mul_sum, mul_div_assoc, mul_assoc]

theorem truncCounterterm_of_lt (c : ℝ → ℝ) (N : ℕ) (ht : t < T) (x : ℝ) :
    truncCounterterm c N T t x = subtraction c N (amplitude T t) (logRadius T t) x := by
  simp only [truncCounterterm, subtraction, waves, modeCoeff_of_lt _ _ ht,
    pow_one, logRadius, Finset.mul_sum, mul_pow, mul_div_assoc, mul_assoc]

theorem truncPotential_of_le (F : ℝ → ℝ) (N : ℕ) (ht : T ≤ t) (x : ℝ) :
    truncPotential F N T t x = 0 := by
  simp [truncPotential, waves, modeCoeff_of_le _ _ ht]

theorem truncCounterterm_of_le (c : ℝ → ℝ) (N : ℕ) (ht : T ≤ t) (x : ℝ) :
    truncCounterterm c N T t x = 0 := by
  simp [truncCounterterm, waves, modeCoeff_of_le _ _ ht]

theorem truncNoise_periodic (f : ℝ → ℝ) (N : ℕ) (T t : ℝ) :
    Function.Periodic (truncNoise f N T t) (2 * π) :=
  waves_periodic N (fun j ↦ modeCoeff 1 j T t) f

theorem truncPotential_periodic (F : ℝ → ℝ) (N : ℕ) (T t : ℝ) :
    Function.Periodic (truncPotential F N T t) (2 * π) := waves_periodic _ _ _

theorem truncCounterterm_periodic (c : ℝ → ℝ) (N : ℕ) (T t : ℝ) :
    Function.Periodic (truncCounterterm c N T t) (2 * π) := waves_periodic _ _ _

theorem truncZ_periodic (F f c : ℝ → ℝ) (N : ℕ) (T t : ℝ) :
    Function.Periodic (truncZ F f c N T t) (2 * π) :=
  waves_periodic N (fun j ↦ modeCoeff 1 j T t ^ 2 / ((2 : ℝ) ^ j) ^ 2)
    (fun u ↦ F u * f u - c u)

/-- A single compact set strictly before `T` supports all four truncations
in the time variable, uniformly in the angle. -/
theorem truncations_time_support (F f c : ℝ → ℝ) (N : ℕ) (T : ℝ) :
    ∃ K : Set ℝ, IsCompact K ∧ K ⊆ Set.Iio T ∧ ∀ t ∉ K, ∀ x : ℝ,
      truncNoise f N T t x = 0 ∧ truncPotential F N T t x = 0 ∧
      truncCounterterm c N T t x = 0 ∧ truncZ F f c N T t x = 0 := by
  let K := ⋃ j ∈ Finset.Icc 2 N, tsupport (modeCoeff 1 j T)
  refine ⟨K, (Finset.Icc 2 N).isCompact_biUnion (fun j hj ↦
    hasCompactSupport_modeCoeff zero_lt_one (Finset.mem_Icc.mp hj).1 T), ?_, ?_⟩
  · intro t ht
    obtain ⟨j, hj, hjt⟩ := Set.mem_iUnion₂.mp ht
    exact (modeCoeff_support_bounds zero_lt_one (Finset.mem_Icc.mp hj).1 hjt).1
  intro t ht x
  have hz (j : ℕ) (hj : j ∈ Finset.Icc 2 N) : modeCoeff 1 j T t = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h ↦ ht (Set.mem_iUnion₂.mpr ⟨j, hj, h⟩))
  unfold truncNoise noiseTerm truncPotential truncCounterterm waves truncZ zTerm
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply Finset.sum_eq_zero <;> intro j hj <;> simp [hz j hj]

namespace RealBump

variable (h : RealBump F f c)
include h

theorem smooth_truncPotential (N : ℕ) (T : ℝ) :
    ContDiff ℝ ∞ (truncPotential F N T).uncurry := by
  unfold Function.uncurry truncPotential waves
  apply ContDiff.sum
  intro j hj
  have ha := contDiff_modeCoeff (k := 1) zero_lt_one (Finset.mem_Icc.mp hj).1 T
  have hf := per_smooth h.support_F h.smooth_F
  fun_prop

theorem smooth_truncCounterterm (N : ℕ) (T : ℝ) :
    ContDiff ℝ ∞ (truncCounterterm c N T).uncurry := by
  unfold Function.uncurry truncCounterterm waves
  apply ContDiff.sum
  intro j hj
  have ha := contDiff_modeCoeff (k := 1) zero_lt_one (Finset.mem_Icc.mp hj).1 T
  have hc := per_smooth h.support_c h.smooth_c
  fun_prop

theorem truncNoise_eq (N : ℕ) (T t x : ℝ) :
    truncNoise f N T t x = -deriv (deriv (truncPotential F N T t)) x := by
  simpa only [one_mul] using!
    h.driver_eq (fun j ↦ modeCoeff 1 j T t) 1 (Finset.Icc 2 N) x

theorem truncZ_eq (N : ℕ) (T t x : ℝ) :
    truncZ F f c N T t x =
      truncPotential F N T t x * truncNoise f N T t x - truncCounterterm c N T t x := by
  rcases lt_or_ge t T with ht | ht
  · rw [h.truncZ_of_lt N ht, truncPotential_of_lt _ _ ht, truncNoise_of_lt _ _ ht,
      truncCounterterm_of_lt _ _ ht]
  · rw [truncZ_of_le _ _ _ _ ht, truncNoise_of_le _ _ ht, truncCounterterm_of_le _ _ ht,
      mul_zero, sub_zero]

/-- The cutoff can be chosen uniformly over the entire history up to `t`,
and works for all four fields. -/
theorem eventually_truncations_eq_past (ht : t < T) :
    ∀ᶠ N : ℕ in atTop, ∀ s ≤ t,
      truncNoise f N T s = noise f T s ∧
      truncPotential F N T s = spatialPotential F T s ∧
      truncCounterterm c N T s = counterterm c T s ∧
      truncZ F f c N T s = fun x ↦ spatialPotential F T s x * noise f T s x -
        counterterm c T s x := by
  obtain ⟨M, hM⟩ := past_cutoff ht
  filter_upwards [eventually_ge_atTop M] with N hN s hs
  have hsT := hs.trans_lt ht
  have hNs := (hM s hs).trans (Nat.cast_le.mpr hN)
  obtain ⟨_, hW, hC⟩ := data_eq hNs F f c
  refine ⟨funext (fun x ↦ (h.truncations_eq hsT hNs x).1), ?_, ?_,
    funext (fun x ↦ (h.truncations_eq hsT hNs x).2)⟩
  · rw [hW]
    exact funext (truncPotential_of_lt F N hsT)
  · rw [hC]
    exact funext (truncCounterterm_of_lt c N hsT)

/-- The agreement holds on a joint space-time neighborhood of each point
before the terminal time. -/
theorem truncations_local {p : ℝ × ℝ} (ht : p.1 < T) :
    ∀ᶠ N : ℕ in atTop, ∀ᶠ q in 𝓝 p,
      truncNoise f N T q.1 q.2 = noise f T q.1 q.2 ∧
      truncPotential F N T q.1 q.2 = spatialPotential F T q.1 q.2 ∧
      truncCounterterm c N T q.1 q.2 = counterterm c T q.1 q.2 ∧
      truncZ F f c N T q.1 q.2 =
        spatialPotential F T q.1 q.2 * noise f T q.1 q.2 - counterterm c T q.1 q.2 := by
  obtain ⟨s, hs, hsT⟩ := exists_between ht
  filter_upwards [h.eventually_truncations_eq_past hsT] with N hN
  filter_upwards [continuous_fst.continuousAt.eventually (gt_mem_nhds hs)] with q hq
  obtain ⟨hξ, hW, hC, hZ⟩ := hN q.1 hq.le
  exact ⟨congrFun hξ q.2, congrFun hW q.2, congrFun hC q.2, congrFun hZ q.2⟩

end RealBump

end GPAM
