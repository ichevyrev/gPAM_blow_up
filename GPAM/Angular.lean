module

public import GPAM.Oscillation
public import GPAM.Polar

/-!
# The angular field in §2.3

The ceiling in the wave definition does not obstruct differentiability.
Near each radius above four only two neighboring frequencies are needed,
including at dyadic radii. Each summand is expressed in a centered logarithmic
chart with two bounded angle parameters using periodicity. The bound
`2 ^ j ≤ 2 * ‖z‖` then yields uniform Cartesian estimates of every order.
-/

@[expose] public section

noncomputable section

open Real Filter Bornology Set
open scoped ContDiff Topology

namespace GPAM

/-- The uncut field `B` on the plane, used in the region `4 < ‖z‖`. -/
def angularWave (f : ℝ → ℝ) (z : ℂ) : ℂ :=
  wave f ⌈logb 2 ‖z‖⌉₊ (logb 2 ‖z‖) z.arg • direction z.arg

theorem angularWave_smul_direction (f : ℝ → ℝ) {r : ℝ} (hr : 0 < r) (x : ℝ) :
    angularWave f (r • direction x) =
      wave f ⌈logb 2 r⌉₊ (logb 2 r) x • direction x := by
  have hw : Function.Periodic (wave f ⌈logb 2 r⌉₊ (logb 2 r)) (2 * π) := waves_periodic _ _ _
  have hd : Function.Periodic direction (2 * π) := periodic_circleMap 0 1
  rw [angularWave, norm_smul_direction hr, periodic_eq_of_angle hw (arg_direction_angle hr x),
    periodic_eq_of_angle hd (arg_direction_angle hr x)]

/-- The active pair at a given logarithmic radius suffices throughout a neighborhood. -/
theorem wave_eventually_two (f : ℝ → ℝ) {y : ℝ} {k : ℕ}
    (hk : 2 ≤ k) (hl : (k : ℝ) ≤ y) (hu : y < k + 1) :
    ∀ᶠ u in 𝓝 y, ∀ x : ℝ, wave f ⌈u⌉₊ u x =
      weight k u * per f (2 ^ k * x) + weight (k + 1) u * per f (2 ^ (k + 1) * x) := by
  have hz : ∀ᶠ u in 𝓝 y, ∀ j ∈ Finset.range k, weight j u = 0 := by
    rw [eventually_all_finset]
    intro j hj
    have hjk : (j : ℝ) + 1 ≤ k := by exact_mod_cast Finset.mem_range.mp hj
    have h : y - j ∉ tsupport psi := fun h ↦ by linarith [(tsupport_psi_subset h).2]
    have hc : ContinuousAt (fun u : ℝ ↦ u - j) y := continuousAt_id.sub continuousAt_const
    exact (notMem_tsupport_iff_eventuallyEq.mp h).comp_tendsto hc.tendsto
  filter_upwards [hz, gt_mem_nhds hu] with u hzero hub x
  have hN : u ≤ ((k + 1 : ℕ) : ℝ) := by simpa using le_of_lt hub
  unfold wave
  rw [waves_stable hN _ (fun j h ↦ h)]
  unfold waves
  have hs : ({k, k + 1} : Finset ℕ) ⊆ Finset.Icc 2 (k + 1) := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    exact Finset.mem_Icc.mpr (by omega)
  rw [← Finset.sum_subset hs, Finset.sum_pair (by omega)]
  intro j hj hj'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj'
  have huj := (Finset.mem_Icc.mp hj).2
  simp only [hzero j (Finset.mem_range.mpr (by omega)), zero_mul]

private def angularTerm (f : ℝ → ℝ) (j : ℕ) (z : ℂ) : ℂ :=
  (weight j (logb 2 ‖z‖) * per f (2 ^ j * z.arg)) • direction z.arg

private theorem angularWave_local (f : ℝ → ℝ) {z : ℂ} (hz : 4 < ‖z‖) :
    ∃ k : ℕ, (k : ℝ) ≤ logb 2 ‖z‖ ∧ logb 2 ‖z‖ < k + 1 ∧
      angularWave f =ᶠ[𝓝 z] angularTerm f k + angularTerm f (k + 1) := by
  have hz₀ : 0 < ‖z‖ := by linarith
  have hy : 2 ≤ logb 2 ‖z‖ := by
    rw [le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) hz₀]
    norm_num
    exact hz.le
  let k := ⌊logb 2 ‖z‖⌋₊
  have hk : 2 ≤ k := Nat.le_floor (by norm_num; exact hy)
  have hl : (k : ℝ) ≤ logb 2 ‖z‖ := Nat.floor_le (by linarith)
  have hu : logb 2 ‖z‖ < k + 1 := Nat.lt_floor_add_one _
  refine ⟨k, hl, hu, ?_⟩
  have hc : ContinuousAt (fun w : ℂ ↦ logb 2 ‖w‖) z :=
    continuous_norm.continuousAt.logb hz₀.ne'
  filter_upwards [hc.eventually (wave_eventually_two f hk hl hu)] with w hw
  rw [angularWave, hw w.arg, add_smul]
  rfl

private def termProfile (f : ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℂ :=
  (psi p.1 * per f p.2.2) • direction p.2.1

private def termCenter (z : ℂ) (j : ℕ) : ℝ × ℝ × ℝ :=
  (logb 2 ‖z‖ - j, z.arg, ((2 ^ j * z.arg : ℝ) : Real.Angle).toReal)

private def termScale (j : ℕ) : ℂ →L[ℝ] (ℝ × ℝ × ℝ) :=
  ((Real.log 2)⁻¹ • Complex.reCLM).prod
    (Complex.imCLM.prod (((2 : ℝ) ^ j) • Complex.imCLM))

private theorem period_dyadic (f : ℝ → ℝ) (j : ℕ) {x y t : ℝ}
    (h : ((x + t : ℝ) : Real.Angle) = (y : Real.Angle)) :
    per f (((2 ^ j * x : ℝ) : Real.Angle).toReal + 2 ^ j * t) = per f (2 ^ j * y) := by
  apply periodic_eq_of_angle (per_periodic f)
  rw [Real.Angle.coe_add, Real.Angle.coe_toReal, ← Real.Angle.coe_add, ← mul_add]
  have h' := congrArg (fun u : Real.Angle ↦ (2 ^ j : ℕ) • u) h
  simpa only [← Real.Angle.coe_nsmul, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] using h'

private theorem angularTerm_local (f : ℝ → ℝ) (j : ℕ) {z : ℂ} (hz : z ≠ 0) :
    angularTerm f j =ᶠ[𝓝 z] termProfile f ∘ polarChart z (termCenter z j) (termScale j) := by
  filter_upwards [eventually_ne_nhds hz] with w hw
  have hr : logb 2 ‖z‖ - j + (Real.log 2)⁻¹ * (centeredLog z w).re = logb 2 ‖w‖ - j := by
    rw [centeredLog, Complex.log_re, norm_div, Real.log_div (norm_ne_zero_iff.mpr hw)
      (norm_ne_zero_iff.mpr hz), logb, logb]
    ring
  have ha := angle_centeredLog hz hw
  have hd : Function.Periodic direction (2 * π) := periodic_circleMap 0 1
  change _ = (psi (logb 2 ‖z‖ - j + (Real.log 2)⁻¹ * (centeredLog z w).re) *
    per f (((2 ^ j * z.arg : ℝ) : Real.Angle).toReal + 2 ^ j * (centeredLog z w).im)) •
      direction (z.arg + (centeredLog z w).im)
  rw [hr, period_dyadic f j ha, periodic_eq_of_angle hd ha]
  rfl

private theorem contDiff_termProfile {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ (per f)) :
    ContDiff ℝ ∞ (termProfile f) := by
  have hd : ContDiff ℝ ∞ direction := contDiff_circleMap 0 1
  exact ((contDiff_psi.comp contDiff_fst).mul (hf.comp (contDiff_snd.comp contDiff_snd))).smul
    (hd.comp (contDiff_fst.comp contDiff_snd))

private theorem contDiffAt_angularTerm {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ (per f))
    (j : ℕ) {z : ℂ} (hz : z ≠ 0) : ContDiffAt ℝ ∞ (angularTerm f j) z :=
  ((contDiff_termProfile hf).contDiffAt.comp z
    (contDiffAt_polarChart hz _ _)).congr_of_eventuallyEq (angularTerm_local f j hz)

private theorem termScale_bound (j : ℕ) {z : ℂ} (hz : 1 ≤ ‖z‖)
    (hj : (j : ℝ) ≤ logb 2 ‖z‖ + 1) :
    ‖termScale j‖ ≤ (2 + ‖(Real.log 2)⁻¹‖) * ‖z‖ := by
  have hz₀ : 0 < ‖z‖ := zero_lt_one.trans_le hz
  have hfreq : (2 : ℝ) ^ j ≤ 2 * ‖z‖ := by
    have h : (j : ℝ) ≤ logb 2 (2 * ‖z‖) := by
      rw [logb_mul (by norm_num) hz₀.ne', logb_self_eq_one (by norm_num), add_comm]
      exact hj
    rw [le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) (by positivity), rpow_natCast] at h
    exact h
  let D := 2 + ‖(Real.log 2)⁻¹‖
  have hD : 2 ≤ D := le_add_of_nonneg_right (norm_nonneg _)
  have hD' : D ≤ D * ‖z‖ := le_mul_of_one_le_right (by linarith) hz
  have hfreq' := hfreq.trans (mul_le_mul_of_nonneg_right hD hz₀.le)
  refine (termScale j).opNorm_le_bound (by positivity) fun u ↦ ?_
  rw [norm_prod_le_iff, norm_prod_le_iff]
  have hr : ‖u.re‖ ≤ ‖u‖ := Complex.abs_re_le_norm u
  have hi : ‖u.im‖ ≤ ‖u‖ := Complex.abs_im_le_norm u
  change ‖(Real.log 2)⁻¹ • u.re‖ ≤ D * ‖z‖ * ‖u‖ ∧
    ‖u.im‖ ≤ D * ‖z‖ * ‖u‖ ∧ ‖((2 : ℝ) ^ j) • u.im‖ ≤ D * ‖z‖ * ‖u‖
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (show 0 ≤ (2 : ℝ) ^ j by positivity)]
  exact ⟨mul_le_mul ((le_add_of_nonneg_left (by norm_num)).trans hD') hr
      (norm_nonneg _) (by linarith), hi.trans (le_mul_of_one_le_left (norm_nonneg _) (by linarith)),
    mul_le_mul hfreq' hi (norm_nonneg _) (by linarith)⟩

private theorem angularTerm_bound {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ (per f)) (n : ℕ) :
    ∃ C : ℝ, ∀ z : ℂ, 1 ≤ ‖z‖ → ∀ j : ℕ, (j : ℝ) ≤ logb 2 ‖z‖ + 1 →
      logb 2 ‖z‖ ≤ j + 1 → ‖iteratedFDeriv ℝ n (angularTerm f j) z‖ ≤ C := by
  have hK : IsCompact (Icc (-1 : ℝ) 1 ×ˢ Icc (-π) π ×ˢ Icc (-π) π) :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨C, hC⟩ := bounded_iteratedFDeriv_comp_polarChart (contDiff_termProfile hf) hK
    (show 0 ≤ 2 + ‖(Real.log 2)⁻¹‖ by positivity) n
  refine ⟨C, fun z hz j hj hj' ↦ ?_⟩
  have hzne : z ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le hz)
  rw [((angularTerm_local f j hzne).iteratedFDeriv ℝ n).eq_of_nhds]
  apply hC z hz _ _ _ (termScale_bound j hz hj)
  refine ⟨?_, Ioc_subset_Icc_self (Complex.arg_mem_Ioc z),
    Ioc_subset_Icc_self (Real.Angle.toReal_mem_Ioc ((2 ^ j * z.arg : ℝ) : Real.Angle))⟩
  change logb 2 ‖z‖ - j ∈ Icc (-1 : ℝ) 1
  constructor <;> linarith

namespace RealBump

variable {F f c : ℝ → ℝ} (h : RealBump F f c)
include h

theorem contDiffOn_angularWave :
    ContDiffOn ℝ ∞ (angularWave f) {z | 4 < ‖z‖} := by
  intro z hz
  obtain ⟨k, _, _, he⟩ := angularWave_local f (z := z) hz
  have hzne : z ≠ 0 := norm_pos_iff.mp (lt_trans (by norm_num : (0 : ℝ) < 4) hz)
  have hs := per_smooth h.support_f h.smooth_f
  exact (((contDiffAt_angularTerm hs k hzne).add
    (contDiffAt_angularTerm hs (k + 1) hzne)).congr_of_eventuallyEq he).contDiffWithinAt

theorem bounded_iteratedFDeriv_angularWave_exterior (n : ℕ) :
    ∃ C : ℝ, ∀ z : ℂ, 4 < ‖z‖ → ‖iteratedFDeriv ℝ n (angularWave f) z‖ ≤ C := by
  have hs := per_smooth h.support_f h.smooth_f
  obtain ⟨C, hC⟩ := angularTerm_bound hs n
  refine ⟨C + C, fun z hz ↦ ?_⟩
  have hz₁ : 1 ≤ ‖z‖ := by linarith
  have hzne : z ≠ 0 := norm_pos_iff.mp (by linarith)
  obtain ⟨k, hl, hu, he⟩ := angularWave_local f hz
  rw [(he.iteratedFDeriv ℝ n).eq_of_nhds, iteratedFDeriv_add_apply
    ((contDiffAt_angularTerm hs k hzne).of_le (by simp))
    ((contDiffAt_angularTerm hs (k + 1) hzne).of_le (by simp))]
  refine (norm_add_le ..).trans (add_le_add (hC z hz₁ k (by linarith) hu.le)
    (hC z hz₁ (k + 1) ?_ ?_)) <;> push_cast <;> linarith

theorem bounded_iteratedFDeriv_angularWave (n : ℕ) :
    ∃ C : ℝ, ∀ᶠ z in cobounded ℂ, ‖iteratedFDeriv ℝ n (angularWave f) z‖ ≤ C := by
  obtain ⟨C, hC⟩ := h.bounded_iteratedFDeriv_angularWave_exterior n
  exact ⟨C, atTop_basis_Ioi.cobounded_of_norm.eventually_iff.mpr ⟨4, trivial, fun z hz ↦ hC z hz⟩⟩

end RealBump

end GPAM
