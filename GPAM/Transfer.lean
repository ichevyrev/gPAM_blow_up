module

public import GPAM.Angular
public import GPAM.Cutoff
import Mathlib.Analysis.Calculus.IteratedDeriv.WithinZpow
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# From a periodic space-time correction to a state coefficient

The polar substitution in §2.3 sends `z` to `(1 - 1 / log ‖z‖, arg z)`.
In a centered chart its derivatives of order `k ≥ 1` are bounded by a constant
times `‖z‖⁻ᵏ`. Combining this with the space-time derivative estimates for the
correction gives the Cartesian decay rate needed by the cutoff construction.
-/

@[expose] public section

noncomputable section

open Real Filter Bornology Set
open scoped ContDiff Topology

namespace GPAM

/-- The uncut correction field `V` in §2.3. -/
def polarCorrection (v : ℝ × ℝ → ℂ) (z : ℂ) : ℂ :=
  v (1 - 1 / Real.log ‖z‖, z.arg)

variable {v : ℝ × ℝ → ℂ} {z : ℂ} {t : ℝ}

theorem polarCorrection_radial
    (hp : ∀ t : ℝ, t < 1 → Function.Periodic (fun x ↦ v (t, x)) (2 * π))
    (ht : t < 1) (x : ℝ) :
    polarCorrection v (radial 1 t x) = v (t, x) := by
  rw [polarCorrection, norm_radial, radius, Real.log_exp, one_div, inv_inv, sub_sub_cancel]
  exact periodic_eq_of_angle (hp t ht) (arg_direction_angle (radius_pos 1 t) x)

private theorem time_of_radius {r : ℝ} (hr : 4 < r) :
    1 - 1 / Real.log r < 1 ∧ radius 1 (1 - 1 / Real.log r) = r := by
  refine ⟨sub_lt_self _ (one_div_pos.mpr (Real.log_pos (by linarith))), ?_⟩
  rw [radius, sub_sub_cancel, one_div, inv_inv, Real.exp_log (by linarith)]

private def correctionChart (z w : ℂ) : ℝ × ℝ :=
  (1 - 1 / polarChart z (Real.log ‖z‖) Complex.reCLM w,
    polarChart z z.arg Complex.imCLM w)

private theorem correctionChart_self (hz : z ≠ 0) :
    correctionChart z z = (1 - 1 / Real.log ‖z‖, z.arg) := by
  rw [correctionChart, polarChart_self hz, polarChart_self hz]

private theorem contDiffAt_correctionChart (hz : 4 < ‖z‖) :
    ContDiffAt ℝ ∞ (correctionChart z) z := by
  have hn : z ≠ 0 := norm_pos_iff.mp (by linarith)
  have he : polarChart z (Real.log ‖z‖) Complex.reCLM z ≠ 0 := by
    rw [polarChart_self hn]
    exact (Real.log_pos (by linarith)).ne'
  exact (contDiffAt_const.sub (contDiffAt_const.div
    (contDiffAt_polarChart hn _ Complex.reCLM) he)).prodMk
      (contDiffAt_polarChart hn _ Complex.imCLM)

private theorem polarCorrection_local
    (hp : ∀ t : ℝ, t < 1 → Function.Periodic (fun x ↦ v (t, x)) (2 * π))
    (hz : 4 < ‖z‖) :
    polarCorrection v =ᶠ[𝓝 z] v ∘ correctionChart z := by
  have hn : z ≠ 0 := norm_pos_iff.mp (by linarith)
  filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hz)] with w hw
  have hw' : w ≠ 0 := norm_pos_iff.mp (by linarith)
  have hr : polarChart z (Real.log ‖z‖) Complex.reCLM w = Real.log ‖w‖ := by
    change Real.log ‖z‖ + (Complex.log (w / z)).re = _
    rw [Complex.log_re, norm_div, Real.log_div (norm_ne_zero_iff.mpr hw')
      (norm_ne_zero_iff.mpr hn), add_sub_cancel]
  rw [Function.comp_apply, correctionChart, hr]
  exact periodic_eq_of_angle (hp _ (time_of_radius hw).1) (angle_centeredLog hn hw').symm

private theorem contDiffAt_correction_center
    (hv : ContDiffOn ℝ ∞ v {p | p.1 < 1}) (hz : 4 < ‖z‖) :
    ContDiffAt ℝ ∞ v (correctionChart z z) := by
  rw [correctionChart_self (norm_pos_iff.mp (by linarith))]
  exact hv.contDiffAt (continuous_fst.continuousAt (gt_mem_nhds (time_of_radius hz).1))

theorem contDiffOn_polarCorrection
    (hv : ContDiffOn ℝ ∞ v {p | p.1 < 1})
    (hp : ∀ t : ℝ, t < 1 → Function.Periodic (fun x ↦ v (t, x)) (2 * π)) :
    ContDiffOn ℝ ∞ (polarCorrection v) {z | 4 < ‖z‖} := by
  intro z hz
  exact (((contDiffAt_correction_center hv hz).comp z
    (contDiffAt_correctionChart hz)).congr_of_eventuallyEq
      (polarCorrection_local hp hz)).contDiffWithinAt

private theorem norm_iteratedFDeriv_reciprocal {x : ℝ} (hx : 1 ≤ x) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun u : ℝ ↦ 1 / u) x‖ ≤ n.factorial := by
  have h := iteratedDerivWithin_one_div n (isOpen_univ (X := ℝ)) (mem_univ x)
  rw [iteratedDerivWithin_univ] at h
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, h, norm_mul, norm_mul, norm_pow,
    norm_neg, norm_one, one_pow, one_mul, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right (by positivity) (zpow_le_one_of_nonpos₀ hx (by omega))

private theorem reciprocal_chart_bound (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, 4 < ‖z‖ →
      ‖iteratedFDeriv ℝ n ((fun u : ℝ ↦ 1 / u) ∘
        polarChart z (Real.log ‖z‖) Complex.reCLM) z‖ ≤ C * ‖z‖⁻¹ ^ n := by
  obtain ⟨M, hM, hM'⟩ := exists_bound_initial_segment n
    (fun i ↦ ‖Complex.reCLM‖ * ‖iteratedFDeriv ℝ i Complex.log 1‖)
  have hM₀ := zero_le_one.trans hM
  refine ⟨n.factorial * (n.factorial : ℝ) * M ^ n, by positivity, fun z hz ↦ ?_⟩
  have hn : z ≠ 0 := norm_pos_iff.mp (by linarith)
  let L := polarChart z (Real.log ‖z‖) Complex.reCLM
  have hL : 1 ≤ L z := by
    rw [show L z = Real.log ‖z‖ from polarChart_self hn _ _,
      Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_three]
  have hg : ContDiffAt ℝ ∞ (fun u : ℝ ↦ 1 / u) (L z) :=
    contDiffAt_const.div contDiffAt_id (by change L z ≠ 0; linarith)
  rw [mul_assoc, ← mul_pow]
  apply iteratedFDeriv_comp_bound_at hg (contDiffAt_polarChart hn _ Complex.reCLM)
  · intro i hi
    exact (norm_iteratedFDeriv_reciprocal hL i).trans (Nat.cast_le.mpr (Nat.factorial_le hi))
  intro i hi hin
  rw [mul_pow]
  refine (norm_iteratedFDeriv_polarChart hn _ Complex.reCLM hi).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((hM' i hin).trans (le_self_pow₀ hM (by omega))) (by positivity)

private theorem correctionChart_bound {n : ℕ} (hn : 1 ≤ n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, 4 < ‖z‖ →
      ‖iteratedFDeriv ℝ n (correctionChart z) z‖ ≤ C * ‖z‖⁻¹ ^ n := by
  obtain ⟨C, hC₀, hC⟩ := reciprocal_chart_bound n
  let D := ‖Complex.imCLM‖ * ‖iteratedFDeriv ℝ n Complex.log 1‖
  refine ⟨max C D, le_max_of_le_left hC₀, fun z hz ↦ ?_⟩
  have hzne : z ≠ 0 := norm_pos_iff.mp (by linarith)
  let u := (fun t : ℝ ↦ 1 / t) ∘ polarChart z (Real.log ‖z‖) Complex.reCLM
  let a := polarChart z z.arg Complex.imCLM
  have hu : ContDiffAt ℝ n u z := by
    apply contDiffAt_const.div ((contDiffAt_polarChart hzne _ _).of_le (by simp))
    rw [polarChart_self hzne]
    exact (Real.log_pos (by linarith)).ne'
  have ha : ContDiffAt ℝ n a z := (contDiffAt_polarChart hzne _ _).of_le (by simp)
  change ‖iteratedFDeriv ℝ n (fun w ↦ (1 - u w, a w)) z‖ ≤ _
  rw [iteratedFDeriv_prodMk (contDiffAt_const.sub hu) ha le_rfl,
    fun_iteratedFDeriv_sub_apply contDiffAt_const hu,
    iteratedFDeriv_const_of_ne (by omega), Pi.zero_apply, zero_sub]
  apply ContinuousMultilinearMap.opNorm_le_bound
  · exact mul_nonneg (le_max_of_le_left hC₀) (by positivity)
  intro m
  rw [ContinuousMultilinearMap.prod_apply, norm_prod_le_iff]
  constructor
  · apply ContinuousMultilinearMap.le_of_opNorm_le
    rw [norm_neg]
    exact (hC z hz).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))
  · apply ContinuousMultilinearMap.le_of_opNorm_le
    refine (norm_iteratedFDeriv_polarChart hzne z.arg Complex.imCLM hn).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)

private theorem correctionChart_bounds (n : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ z : ℂ, 4 < ‖z‖ → ∀ i : ℕ, 1 ≤ i → i ≤ n →
      ‖iteratedFDeriv ℝ i (correctionChart z) z‖ ≤ (D * ‖z‖⁻¹) ^ i := by
  have h (i : ℕ) : ∃ C : ℝ, 1 ≤ i → ∀ z : ℂ, 4 < ‖z‖ →
      ‖iteratedFDeriv ℝ i (correctionChart z) z‖ ≤ C * ‖z‖⁻¹ ^ i := by
    by_cases hi : 1 ≤ i
    · obtain ⟨C, _, hC⟩ := correctionChart_bound hi
      exact ⟨C, fun _ ↦ hC⟩
    exact ⟨0, fun h ↦ False.elim (hi h)⟩
  choose C hC using h
  obtain ⟨D, hD, hD'⟩ := exists_bound_initial_segment n C
  refine ⟨D, zero_lt_one.trans_le hD, fun z hz i hi hin ↦ ?_⟩
  rw [mul_pow]
  exact (hC i hi z hz).trans (mul_le_mul_of_nonneg_right
    ((hD' i hin).trans (le_self_pow₀ hD (by omega))) (by positivity))

section Estimates

variable (hv : ContDiffOn ℝ ∞ v {p | p.1 < 1})
    (hp : ∀ t : ℝ, t < 1 → Function.Periodic (fun x ↦ v (t, x)) (2 * π))
    (hb : ∃ C : ℝ, ∀ t : ℝ, t < 1 → 4 < radius 1 t → ∀ x : ℝ, ‖v (t, x)‖ ≤ C)
    (hd : ∀ n : ℕ, 1 ≤ n → ∃ C : ℝ, 0 < C ∧
      ∀ t : ℝ, t < 1 → 4 < radius 1 t → ∀ x : ℝ, ‖iteratedFDeriv ℝ n v (t, x)‖ ≤
        C * radius 1 t ^ (n - 1) * (1 + Real.log (radius 1 t)) ^ (2 * n + 3))

include hb in
theorem polarCorrection_bounded :
    ∃ C : ℝ, ∀ z : ℂ, 4 < ‖z‖ → ‖polarCorrection v z‖ ≤ C := by
  obtain ⟨C, hC⟩ := hb
  refine ⟨C, fun z hz ↦ ?_⟩
  obtain ⟨ht, hr⟩ := time_of_radius hz
  exact hC _ ht (hr.symm ▸ hz) z.arg

include hb hd in
private theorem correction_center_bounds (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, 4 < ‖z‖ → ∀ i : ℕ, i ≤ n →
      ‖iteratedFDeriv ℝ i v (correctionChart z z)‖ ≤
        C * ‖z‖ ^ (n - 1) * (1 + Real.log ‖z‖) ^ (2 * n + 3) := by
  have h (i : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, t < 1 → 4 < radius 1 t → ∀ x : ℝ,
      ‖iteratedFDeriv ℝ i v (t, x)‖ ≤
        C * radius 1 t ^ (i - 1) * (1 + Real.log (radius 1 t)) ^ (2 * i + 3) := by
    cases i with
    | succ i => exact hd (i + 1) (by omega)
    | zero =>
      obtain ⟨C, hC⟩ := hb
      refine ⟨max 1 C, zero_lt_one.trans_le (le_max_left ..), fun t ht hr x ↦ ?_⟩
      rw [norm_iteratedFDeriv_zero, Nat.zero_sub, pow_zero, mul_one]
      have hL : 1 ≤ 1 + Real.log (radius 1 t) :=
        le_add_of_nonneg_right (Real.log_nonneg (by linarith))
      exact (hC t ht hr x).trans ((le_max_right ..).trans
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hL)))
  choose C hC₀ hC using h
  obtain ⟨B, hB, hB'⟩ := exists_bound_initial_segment n C
  refine ⟨B, zero_lt_one.trans_le hB, fun z hz i hi ↦ ?_⟩
  obtain ⟨ht, hr⟩ := time_of_radius hz
  rw [correctionChart_self (norm_pos_iff.mp (by linarith))]
  have h' := hC i _ ht (hr.symm ▸ hz) z.arg
  rw [hr] at h'
  have hz₁ : 1 ≤ ‖z‖ := by linarith
  have hL : 1 ≤ 1 + Real.log ‖z‖ := le_add_of_nonneg_right (Real.log_nonneg hz₁)
  have hc := hC₀ i
  have hb₀ := zero_lt_one.trans_le hB
  refine h'.trans ?_
  gcongr
  exact hB' i hi

include hv hp hb hd

/-- At every positive order the space-time growth loses one power of radius
against the corresponding power from the coordinate change. -/
theorem norm_iteratedFDeriv_polarCorrection {n : ℕ} (hn : 1 ≤ n) :
    ∃ C : ℝ, ∀ z : ℂ, 4 < ‖z‖ → ‖iteratedFDeriv ℝ n (polarCorrection v) z‖ ≤
      C * ((1 + Real.log ‖z‖) ^ (2 * n + 3) / ‖z‖) := by
  obtain ⟨C, _, hC⟩ := correction_center_bounds hb hd n
  obtain ⟨D, _, hD⟩ := correctionChart_bounds n
  refine ⟨n.factorial * C * D ^ n, fun z hz ↦ ?_⟩
  rw [((polarCorrection_local hp hz).iteratedFDeriv ℝ n).eq_of_nhds]
  refine (iteratedFDeriv_comp_bound_at (contDiffAt_correction_center hv hz)
    (contDiffAt_correctionChart hz) n (hC z hz) (hD z hz)).trans_eq ?_
  have hz₀ : 0 < ‖z‖ := by linarith
  cases n with
  | zero => omega
  | succ k =>
    rw [Nat.succ_sub_one, mul_pow, inv_pow, pow_succ ‖z‖]
    field_simp

/-- The polar correction satisfies the hypotheses needed in the cutoff argument. -/
theorem polarCorrection_bounds :
    (∀ n : ℕ, ∃ C : ℝ, ∀ᶠ z in cobounded ℂ, ‖iteratedFDeriv ℝ n (polarCorrection v) z‖ ≤ C) ∧
      Tendsto (fderiv ℝ (polarCorrection v)) (cobounded ℂ) (𝓝 0) := by
  apply exterior_derivative_bounds_of_log
  · obtain ⟨C, hC⟩ := polarCorrection_bounded hb
    exact ⟨C, atTop_basis_Ioi.cobounded_of_norm.eventually_iff.mpr ⟨4, trivial, fun z hz ↦ hC z hz⟩⟩
  intro n hn
  obtain ⟨C, hC⟩ := norm_iteratedFDeriv_polarCorrection hv hp hb hd hn
  exact ⟨C, atTop_basis_Ioi.cobounded_of_norm.eventually_iff.mpr ⟨4, trivial, fun z hz ↦ hC z hz⟩⟩

/-- The same coefficient interpolates the prescribed wave along every angle
and time in the exterior regime. -/
theorem RealBump.eventually_exists_polar_coeff {F f c : ℝ → ℝ} (h : RealBump F f c) :
    ∀ᶠ R : ℝ in atTop, ∃ g : ℂ → ℂ, ContDiff ℝ ∞ g ∧
      (∀ n : ℕ, ∃ C : ℝ, ∀ z, ‖iteratedFDeriv ℝ n g z‖ ≤ C) ∧
      ∀ t : ℝ, t < 1 → 2 * R ≤ radius 1 t → ∀ x : ℝ,
        g (radial 1 t x + v (t, x)) = oscillation f 1 t x • direction x := by
  obtain ⟨hVb, hdV⟩ := polarCorrection_bounds hv hp hb hd
  filter_upwards [eventually_exists_smoothBounded_coeff (contDiffOn_polarCorrection hv hp)
    hVb hdV h.contDiffOn_angularWave h.bounded_iteratedFDeriv_angularWave] with R hR
  obtain ⟨g, hg, hgb, he⟩ := hR
  refine ⟨g, hg, hgb, fun t ht hr x ↦ ?_⟩
  have he' := he (radial 1 t x) (by rwa [norm_radial])
  rw [polarCorrection_radial hp ht] at he'
  exact he'.trans (angularWave_smul_direction f (radius_pos 1 t) x)

end Estimates

end GPAM
