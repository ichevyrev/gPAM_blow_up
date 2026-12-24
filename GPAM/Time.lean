module

public import GPAM.Profile
public import GPAM.Scales
public import GPAM.Weights
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Smooth time coefficients and their derivatives

The factor `modeCoeff k j T` is the amplitude times the `k`-th power of a
dyadic weight, extended by zero at and after `T`. In §§2–3 of
`counterexample.tex` the driver and its potential use `k = 1`, while the
heat correction uses `k = 2`.
-/

public section
noncomputable section

open Real Set Filter Topology
open scoped ContDiff

namespace GPAM

/-- The time coefficient of the dyadic mode with frequency `2^j`. -/
@[expose] def modeCoeff (k j : ℕ) (T t : ℝ) : ℝ :=
  if t < T then amplitude T t * weight j (logb 2 (radius T t)) ^ k else 0

theorem modeCoeff_of_lt (k j : ℕ) {T t : ℝ} (ht : t < T) :
    modeCoeff k j T t = amplitude T t * weight j (logb 2 (radius T t)) ^ k :=
  ite_eq_left ht

theorem modeCoeff_of_le (k j : ℕ) {T t : ℝ} (ht : T ≤ t) : modeCoeff k j T t = 0 :=
  ite_eq_right ht.not_gt

private theorem log_two_pos : 0 < log 2 := log_pos (by norm_num)

private theorem log_dyadic_nonneg (j : ℕ) : 0 ≤ log ((2 : ℝ) ^ j) :=
  log_nonneg (one_le_pow₀ (by norm_num))

private theorem log_dyadic_sub_pos {j : ℕ} (hj : 2 ≤ j) :
    0 < log ((2 : ℝ) ^ j) - log 2 := by
  rw [log_pow, sub_pos]
  exact lt_mul_of_one_lt_left log_two_pos (by exact_mod_cast (show 1 < j by omega))

private theorem shifted_log (j : ℕ) (T t : ℝ) :
    logb 2 (radius T t) - j = ((T - t)⁻¹ - log ((2 : ℝ) ^ j)) / log 2 := by
  rw [← log_div_log, radius, log_exp, log_pow, sub_div, mul_div_cancel_right₀ _ log_two_pos.ne']

/-- The coefficient has support in a bounded interval strictly before `T`. -/
theorem tsupport_modeCoeff_subset {k j : ℕ} (hk : 0 < k) (hj : 2 ≤ j) (T : ℝ) :
    tsupport (modeCoeff k j T) ⊆
      Icc (T - (log ((2 : ℝ) ^ j) - log 2)⁻¹) (T - (log ((2 : ℝ) ^ j) + log 2)⁻¹) := by
  refine closure_minimal ?_ isClosed_Icc
  intro t ht
  change modeCoeff k j T t ≠ 0 at ht
  have ht' : t < T := lt_of_not_ge (fun h ↦ ht (modeCoeff_of_le k j h))
  have hw : weight j (logb 2 (radius T t)) ≠ 0 := by
    intro hz
    exact ht (by rw [modeCoeff_of_lt k j ht', hz, zero_pow hk.ne', mul_zero])
  have hs := weight_mem_of_ne_zero hw
  rw [shifted_log, mem_Ioo, lt_div_iff₀ log_two_pos, div_lt_iff₀ log_two_pos] at hs
  have h₁ := (le_inv_comm₀ (log_dyadic_sub_pos hj) (sub_pos.mpr ht')).mp (by linarith [hs.1])
  have h₂ := (inv_le_comm₀ (sub_pos.mpr ht') (add_pos_of_nonneg_of_pos
    (log_dyadic_nonneg j) log_two_pos)).mp (by linarith [hs.2])
  exact ⟨by linarith, by linarith⟩

theorem hasCompactSupport_modeCoeff {k j : ℕ} (hk : 0 < k) (hj : 2 ≤ j) (T : ℝ) :
    HasCompactSupport (modeCoeff k j T) :=
  isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (tsupport_modeCoeff_subset hk hj T)

theorem modeCoeff_support_bounds {k j : ℕ} {T t : ℝ} (hk : 0 < k) (hj : 2 ≤ j)
    (ht : t ∈ tsupport (modeCoeff k j T)) :
    t < T ∧ (T - t)⁻¹ - log ((2 : ℝ) ^ j) ∈ Icc (-log 2) (log 2) := by
  obtain ⟨hl, hu⟩ := tsupport_modeCoeff_subset hk hj T ht
  have hp := add_pos_of_nonneg_of_pos (log_dyadic_nonneg j) log_two_pos
  have h := hu.trans_lt (sub_lt_self _ (inv_pos.mpr hp))
  have h₁ := (le_inv_comm₀ (log_dyadic_sub_pos hj) (sub_pos.mpr h)).mpr (by linarith)
  have h₂ := (inv_le_comm₀ (sub_pos.mpr h) hp).mpr (by linarith)
  exact ⟨h, by linarith, by linarith⟩

/-- Before any time strictly smaller than `T`, only finitely many modes have appeared. -/
theorem eventually_modeCoeff_past_zero {k : ℕ} (hk : 0 < k) {T t : ℝ} (ht : t < T) :
    ∀ᶠ j : ℕ in atTop, ∀ u ≤ t, u ∉ tsupport (modeCoeff k j T) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (((T - t)⁻¹ + log 2) / log 2)
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop 2] with j hj hj' u hu
  intro hs
  have hl := (modeCoeff_support_bounds hk hj' hs).2.1
  rw [log_pow] at hl
  have h := (div_lt_iff₀ log_two_pos).mp (hN.trans_le (Nat.cast_le.mpr hj))
  linarith [inv_anti₀ (sub_pos.mpr ht) (sub_le_sub_left hu T)]

theorem contDiff_modeCoeff {k j : ℕ} (hk : 0 < k) (hj : 2 ≤ j) (T : ℝ) :
    ContDiff ℝ ∞ (modeCoeff k j T) := by
  apply contDiff_iff_contDiffAt.mpr
  intro t
  by_cases ht : t ∈ tsupport (modeCoeff k j T)
  · have ht' := (modeCoeff_support_bounds hk hj ht).1
    have hs : ContDiffAt ℝ ∞ (fun x ↦ (T - x)⁻¹) t :=
      (contDiffAt_const.sub contDiffAt_id).inv (sub_pos.mpr ht').ne'
    have hc : ContDiffAt ℝ ∞ (fun _ : ℝ ↦ (1 : ℝ)) t := contDiffAt_const
    have h := (hs.exp.mul (hc.add (hs.pow 2))).mul
      (((contDiff_weight j).contDiffAt.comp t (hs.div_const (log 2))).pow k)
    apply h.congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds ht'] with x hx
    rw [modeCoeff_of_lt k j hx, amplitude, radius, ← log_div_log, log_exp]
    rfl
  · exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp ht)

/- Write `L = 1 + log n` and normalize using `u = L⁻¹`, `x = s - log n`.
Then `s/L = 1 + u*(x-1)`, and each time derivative brings out a factor
`L²`. What remains is a smooth function of `(u,x)` on a fixed rectangle. -/

private def modePoint (j : ℕ) (T t : ℝ) : ℝ × ℝ :=
  ((1 + log ((2 : ℝ) ^ j))⁻¹, (T - t)⁻¹ - log ((2 : ℝ) ^ j))

private def scaledMode (k : ℕ) : ℕ → ℝ × ℝ → ℝ
  | 0 => fun z ↦ exp z.2 * (z.1 ^ 2 + (1 + z.1 * (z.2 - 1)) ^ 2) * psi (z.2 / log 2) ^ k
  | q + 1 => fun z ↦ (1 + z.1 * (z.2 - 1)) ^ 2 * fderiv ℝ (scaledMode k q) z (0, 1)

private theorem contDiff_scaledMode (k q : ℕ) : ContDiff ℝ ∞ (scaledMode k q) := by
  induction q with
  | zero =>
    rw [scaledMode]
    have h : ContDiff ℝ ∞ (fun z : ℝ × ℝ ↦ psi (z.2 / log 2)) :=
      contDiff_psi.comp (contDiff_snd.div_const _)
    exact ContDiff.mul (by fun_prop) (h.pow k)
  | succ q ih =>
    rw [scaledMode]
    exact ContDiff.mul (by fun_prop) ((ih.fderiv_right (by simp)).clm_apply contDiff_const)

private theorem modePoint_hasDerivAt (j : ℕ) {T t : ℝ} (ht : t < T) :
    HasDerivAt (modePoint j T) (((T - t)⁻¹) ^ 2 • ((0, 1) : ℝ × ℝ)) t := by
  have hs : HasDerivAt (fun x ↦ (T - x)⁻¹) (((T - t)⁻¹) ^ 2) t := by
    simpa only [Pi.inv_apply, inv_pow, neg_neg, one_div] using!
      ((hasDerivAt_id' t).const_sub T).inv (sub_pos.mpr ht).ne'
  rw [Prod.smul_mk, smul_zero, smul_eq_mul, mul_one]
  exact (hasDerivAt_const t _).prodMk (hs.sub_const _)

private theorem scaled_time (j : ℕ) (T t : ℝ) :
    (1 + log ((2 : ℝ) ^ j)) * (1 + (modePoint j T t).1 * ((modePoint j T t).2 - 1)) =
      (T - t)⁻¹ := by
  have h : 0 < 1 + log ((2 : ℝ) ^ j) := by linarith [log_dyadic_nonneg j]
  dsimp only [modePoint]
  rw [mul_add, ← mul_assoc, mul_inv_cancel₀ h.ne']
  ring

private theorem modeCoeff_scaled (k j : ℕ) {T t : ℝ} (ht : t < T) :
    modeCoeff k j T t = 2 ^ j * (1 + log ((2 : ℝ) ^ j)) ^ 2 * scaledMode k 0 (modePoint j T t) := by
  let L := 1 + log ((2 : ℝ) ^ j)
  let z := modePoint j T t
  have hL : 0 < L := add_pos_of_pos_of_nonneg zero_lt_one (log_dyadic_nonneg j)
  have h₁ : L * z.1 = 1 := mul_inv_cancel₀ hL.ne'
  have h₂ : (2 : ℝ) ^ j * exp z.2 = radius T t := by
    dsimp only [z, modePoint]
    rw [exp_sub, exp_log (by positivity), mul_div_cancel₀ _ (by positivity)]
    rfl
  have h₃ : L ^ 2 * (z.1 ^ 2 + (1 + z.1 * (z.2 - 1)) ^ 2) = 1 + ((T - t)⁻¹) ^ 2 := by
    rw [mul_add, ← mul_pow, ← mul_pow, h₁, one_pow, scaled_time]
  have hw : weight j (logb 2 (radius T t)) = psi (z.2 / log 2) := by
    rw [weight, shifted_log]
    rfl
  rw [modeCoeff_of_lt k j ht, hw, amplitude, ← h₂, ← h₃, scaledMode]
  change _ = 2 ^ j * L ^ 2 * (exp z.2 * (z.1 ^ 2 + (1 + z.1 * (z.2 - 1)) ^ 2) *
    psi (z.2 / log 2) ^ k)
  ring

private theorem iteratedDeriv_modeCoeff_scaled (k j q : ℕ) {T t : ℝ} (ht : t < T) :
    iteratedDeriv q (modeCoeff k j T) t =
      2 ^ j * (1 + log ((2 : ℝ) ^ j)) ^ (2 * q + 2) * scaledMode k q (modePoint j T t) := by
  induction q generalizing t with
  | zero =>
    rw [iteratedDeriv_zero]
    exact modeCoeff_scaled k j ht
  | succ q ih =>
    have hd := ((contDiff_scaledMode k q).differentiable (by simp)
      (modePoint j T t)).hasFDerivAt.comp_hasDerivAt t (modePoint_hasDerivAt j ht)
    have hd' := (hd.const_mul (2 ^ j * (1 + log ((2 : ℝ) ^ j)) ^ (2 * q + 2)))
    have he := hd'.congr_of_eventuallyEq (f₁ := iteratedDeriv q (modeCoeff k j T)) (by
      filter_upwards [gt_mem_nhds ht] with x hx using ih hx)
    rw [iteratedDeriv_succ, he.deriv, map_smul, smul_eq_mul, scaledMode,
      show 2 * (q + 1) + 2 = 2 * q + 2 + 2 by omega, pow_add _ _ 2]
    have hs := congrArg (fun x : ℝ ↦ x ^ 2) (scaled_time j T t)
    rw [mul_pow] at hs
    rw [← hs]
    ring

/-- Every fixed time derivative costs at most two further powers of the logarithm.
The constant is uniform in the frequency, terminal time, and evaluation time. -/
theorem modeCoeff_deriv_bound {k : ℕ} (hk : 0 < k) (q : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, 2 ≤ j → ∀ T t : ℝ,
      |iteratedDeriv q (modeCoeff k j T) t| ≤
        C * 2 ^ j * (1 + log ((2 : ℝ) ^ j)) ^ (2 * q + 2) := by
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (-log 2) (log 2)) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
    (contDiff_scaledMode k q).continuous.continuousOn
  have hp : 0 < max 1 C := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨max 1 C, hp, ?_⟩
  intro j hj T t
  have hL : 1 ≤ 1 + log ((2 : ℝ) ^ j) := le_add_of_nonneg_right (log_dyadic_nonneg j)
  have hL' := zero_lt_one.trans_le hL
  by_cases ht : t ∈ tsupport (modeCoeff k j T)
  · obtain ⟨ht', hx⟩ := modeCoeff_support_bounds hk hj ht
    have h := hC (modePoint j T t) ⟨⟨(inv_pos.mpr hL').le, inv_le_one_of_one_le₀ hL⟩, hx⟩
    rw [Real.norm_eq_abs] at h
    rw [iteratedDeriv_modeCoeff_scaled k j q ht', abs_mul, abs_of_pos (by positivity),
      mul_assoc (max 1 C), mul_comm (max 1 C)]
    exact mul_le_mul_of_nonneg_left (h.trans (le_max_right _ _)) (by positivity)
  · rw [(notMem_tsupport_iff_eventuallyEq.mp ht).iteratedDeriv_eq q, iteratedDeriv_const_zero,
      abs_zero]
    positivity

/-- The `n⁻²` factor of the spatial potential gives a summable majorant for
each time derivative, uniformly over all times. -/
theorem modeCoeff_deriv_summable {k : ℕ} (hk : 0 < k) (q : ℕ) :
    ∃ M : ℕ → ℝ, Summable M ∧ ∀ j : ℕ, 2 ≤ j → ∀ T t : ℝ,
      |iteratedDeriv q (modeCoeff k j T) t / ((2 : ℝ) ^ j) ^ 2| ≤ M j := by
  obtain ⟨C, _, hC⟩ := modeCoeff_deriv_bound hk q
  have hs := (summable_dyadic_log_pow_mul_rpow (2 * q + 2)
    (by norm_num : (-1 : ℝ) < 0)).mul_left C
  refine ⟨_, hs, ?_⟩
  intro j hj T t
  have h := abs_of_nonneg (sq_nonneg ((2 : ℝ) ^ j))
  rw [abs_div, h, Real.rpow_neg_one]
  apply (div_le_div_of_nonneg_right (hC j hj T t) (by positivity)).trans_eq
  field_simp

end GPAM
