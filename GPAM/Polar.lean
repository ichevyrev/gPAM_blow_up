module

public import GPAM.Profile
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Centered logarithmic coordinates on the plane

Near a nonzero complex number `z`, the function `w ↦ log (w/z)` is smooth
regardless of the branch cut at `z`. Its derivatives of order `k` cost a
factor `‖z‖⁻ᵏ`. We use this to bound smooth functions in polar coordinates
even with angular frequencies growing linearly in the radius.
-/

@[expose] public section

noncomputable section

open Real Filter Set
open scoped ContDiff Topology

namespace GPAM

theorem periodic_eq_of_angle {α : Type*} {f : ℝ → α} (hf : Function.Periodic f (2 * π))
    {x y : ℝ} (h : (x : Real.Angle) = (y : Real.Angle)) : f x = f y := by
  exact (hf.lift_coe x).symm.trans ((congrArg hf.lift h).trans (hf.lift_coe y))

theorem arg_direction_angle {r : ℝ} (hr : 0 < r) (x : ℝ) :
    (Complex.arg (r • direction x) : Real.Angle) = (x : Real.Angle) := by
  rw [Complex.real_smul, Complex.arg_real_mul _ hr, direction, circleMap_zero,
    Complex.ofReal_one, one_mul, Complex.arg_exp_mul_I, Real.Angle.coe_toIocMod]

theorem norm_smul_direction {r : ℝ} (hr : 0 < r) (x : ℝ) : ‖r • direction x‖ = r := by
  rw [norm_smul, norm_direction, mul_one, Real.norm_of_nonneg hr.le]

/-- Coordinates measured relative to the center of the chart. -/
def centeredLog (z w : ℂ) : ℂ := Complex.log (w / z)

variable {z w : ℂ}

theorem centeredLog_self (hz : z ≠ 0) : centeredLog z z = 0 := by
  simp [centeredLog, hz]

theorem angle_centeredLog (hz : z ≠ 0) (hw : w ≠ 0) :
    ((z.arg + (centeredLog z w).im : ℝ) : Real.Angle) = (w.arg : Real.Angle) := by
  rw [centeredLog, Complex.log_im, Real.Angle.coe_add, Complex.arg_div_coe_angle hw hz,
    add_sub_cancel]

theorem contDiffAt_centeredLog (hz : z ≠ 0) : ContDiffAt ℝ ∞ (centeredLog z) z := by
  have h : z / z ∈ Complex.slitPlane := by rw [div_self hz]; exact Complex.one_mem_slitPlane
  exact ((Complex.contDiffAt_log h).restrict_scalars ℝ).comp (f := fun w ↦ w / z) z
    (contDiffAt_id.div_const z)

theorem norm_iteratedFDeriv_centeredLog (hz : z ≠ 0) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (centeredLog z) z‖ ≤
      ‖iteratedFDeriv ℝ n Complex.log 1‖ * ‖z‖⁻¹ ^ n := by
  let L : ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ z⁻¹
  have hL : ‖L‖ ≤ ‖z‖⁻¹ := by
    refine L.opNorm_le_bound (by positivity) fun u ↦ ?_
    change ‖z⁻¹ * u‖ ≤ _
    rw [norm_mul, norm_inv]
  have hlog : ContDiffOn ℝ ∞ Complex.log Complex.slitPlane :=
    fun x hx ↦ ((Complex.contDiffAt_log hx).restrict_scalars ℝ).contDiffWithinAt
  have he : centeredLog z = Complex.log ∘ L := by
    funext w
    rw [centeredLog, div_eq_inv_mul]
    rfl
  have hLz : L z = 1 := inv_mul_cancel₀ hz
  have hx : L z ∈ Complex.slitPlane := hLz.symm ▸ Complex.one_mem_slitPlane
  have ho := Complex.isOpen_slitPlane
  have hp := ho.preimage L.continuous
  rw [he, ← iteratedFDerivWithin_of_isOpen n hp (show z ∈ L ⁻¹' Complex.slitPlane from hx),
    L.iteratedFDerivWithin_comp_right hlog ho.uniqueDiffOn hp.uniqueDiffOn hx (by simp),
    iteratedFDerivWithin_of_isOpen n ho hx, hLz]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le ..).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  gcongr

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Affine rescaling of the logarithmic chart. The linear map can multiply
the angle by a frequency, and the base point can absorb a full period. -/
def polarChart (z : ℂ) (p : E) (A : ℂ →L[ℝ] E) (w : ℂ) : E :=
  p + A (centeredLog z w)

theorem polarChart_self (hz : z ≠ 0) (p : E) (A : ℂ →L[ℝ] E) : polarChart z p A z = p := by
  simp [polarChart, centeredLog_self hz]

theorem contDiffAt_polarChart (hz : z ≠ 0) (p : E) (A : ℂ →L[ℝ] E) :
    ContDiffAt ℝ ∞ (polarChart z p A) z :=
  contDiffAt_const.add (A.contDiff.contDiffAt.comp z (contDiffAt_centeredLog hz))

theorem norm_iteratedFDeriv_polarChart (hz : z ≠ 0) (p : E) (A : ℂ →L[ℝ] E)
    {n : ℕ} (hn : 1 ≤ n) :
    ‖iteratedFDeriv ℝ n (polarChart z p A) z‖ ≤
      ‖A‖ * (‖iteratedFDeriv ℝ n Complex.log 1‖ * ‖z‖⁻¹ ^ n) := by
  have hc : ContDiffAt ℝ n (A ∘ centeredLog z) z :=
    A.contDiff.contDiffAt.comp z ((contDiffAt_centeredLog hz).of_le (by simp))
  change ‖iteratedFDeriv ℝ n ((fun _ : ℂ ↦ p) + (A ∘ centeredLog z)) z‖ ≤ _
  rw [iteratedFDeriv_add_apply contDiffAt_const hc,
    iteratedFDeriv_const_of_ne (by omega), Pi.zero_apply, zero_add]
  exact (A.norm_iteratedFDeriv_comp_left (contDiffAt_centeredLog hz) (by simp)).trans
    (mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_centeredLog hz n) (norm_nonneg _))

/-- Pointwise composition bound for functions smooth near the relevant points. -/
theorem iteratedFDeriv_comp_bound_at {f : ℂ → E} {g : E → F} (hg : ContDiffAt ℝ ∞ g (f z))
    (hf : ContDiffAt ℝ ∞ f z) (n : ℕ) {C D : ℝ}
    (hC : ∀ i : ℕ, i ≤ n → ‖iteratedFDeriv ℝ i g (f z)‖ ≤ C)
    (hD : ∀ i : ℕ, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i f z‖ ≤ D ^ i) :
    ‖iteratedFDeriv ℝ n (g ∘ f) z‖ ≤ n.factorial * C * D ^ n := by
  obtain ⟨s, hs, hfs⟩ := hf.contDiffOn (m := n) (by simp) (by simp)
  obtain ⟨t, ht, hgt⟩ := hg.contDiffOn (m := n) (by simp) (by simp)
  obtain ⟨v, hv, hvo, hzv⟩ := mem_nhds_iff.mp ht
  obtain ⟨u, hu, huo, hzu⟩ := mem_nhds_iff.mp
    (inter_mem hs (hf.continuousAt (hvo.mem_nhds hzv)))
  rw [← iteratedFDerivWithin_of_isOpen n huo hzu]
  apply norm_iteratedFDerivWithin_comp_le (hgt.mono hv)
    (hfs.mono (hu.trans inter_subset_left)) le_rfl hvo.uniqueDiffOn huo.uniqueDiffOn
    (fun _ hx ↦ (hu hx).2) hzu
  · intro i hi
    rw [iteratedFDerivWithin_of_isOpen i hvo hzv]
    exact hC i hi
  · intro i hi hin
    rw [iteratedFDerivWithin_of_isOpen i huo hzu]
    exact hD i hi hin

theorem exists_bound_initial_segment (n : ℕ) (u : ℕ → ℝ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ i : ℕ, i ≤ n → u i ≤ B := by
  obtain ⟨B, hB⟩ := ((Set.finite_Iic n).image u).bddAbove
  exact ⟨max 1 B, le_max_left .., fun i hi ↦
    (hB (Set.mem_image_of_mem u hi)).trans (le_max_right ..)⟩

/-- Uniform Cartesian bounds for functions given in logarithmic coordinates
with base points in a fixed compact set and frequencies bounded by `D * ‖z‖`. -/
theorem bounded_iteratedFDeriv_comp_polarChart {g : E → F} (hg : ContDiff ℝ ∞ g)
    {K : Set E} (hK : IsCompact K) {D : ℝ} (hD : 0 ≤ D) (n : ℕ) :
    ∃ C : ℝ, ∀ z : ℂ, 1 ≤ ‖z‖ → ∀ p ∈ K, ∀ A : ℂ →L[ℝ] E, ‖A‖ ≤ D * ‖z‖ →
      ‖iteratedFDeriv ℝ n (g ∘ polarChart z p A) z‖ ≤ C := by
  have hb (i : ℕ) : ∃ U : ℝ, ∀ p ∈ K, ‖iteratedFDeriv ℝ i g p‖ ≤ U :=
    hK.exists_bound_of_continuousOn (hg.continuous_iteratedFDeriv (by simp)).continuousOn
  choose U hU using hb
  obtain ⟨B, _, hB⟩ := exists_bound_initial_segment n U
  obtain ⟨M, hM, hM'⟩ := exists_bound_initial_segment n
    (fun i ↦ D * ‖iteratedFDeriv ℝ i Complex.log 1‖)
  refine ⟨n.factorial * B * M ^ n, fun z hz p hp A hA ↦ ?_⟩
  have hz₀ : 0 < ‖z‖ := zero_lt_one.trans_le hz
  have hzne := norm_pos_iff.mp hz₀
  apply iteratedFDeriv_comp_bound_at hg.contDiffAt (contDiffAt_polarChart hzne p A) n
  · intro i hi
    rw [polarChart_self hzne]
    exact (hU i p hp).trans (hB i hi)
  intro i hi hin
  have hpow : ‖z‖ ≤ ‖z‖ ^ i := le_self_pow₀ hz (by omega)
  refine (norm_iteratedFDeriv_polarChart hzne p A hi).trans ?_
  calc
    _ ≤ (D * ‖z‖ ^ i) * (‖iteratedFDeriv ℝ i Complex.log 1‖ * ‖z‖⁻¹ ^ i) :=
      mul_le_mul_of_nonneg_right (hA.trans (mul_le_mul_of_nonneg_left hpow hD)) (by positivity)
    _ = D * ‖iteratedFDeriv ℝ i Complex.log 1‖ := by
      rw [mul_mul_mul_comm, ← mul_pow, mul_inv_cancel₀ hz₀.ne', one_pow, mul_one]
    _ ≤ M ^ i := (hM' i hin).trans (le_self_pow₀ hM (by omega))

end GPAM
