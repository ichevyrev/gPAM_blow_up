module

public import GPAM.BoundedInverse
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Cutting off exterior fields in §2.3

The exterior fields need only be smooth outside a fixed ball. Their values inside
the ball can be arbitrary. A fixed smooth profile evaluated at `‖x‖ / R` gives a
radial cutoff whose derivative is uniformly of order `1 / R`. For large `R` the
cutoff correction therefore meets the smallness condition of the inverse theorem.
-/

@[expose] public section

noncomputable section

open Filter Bornology
open scoped ContDiff Topology

namespace GPAM

variable {E F : Type*} [NormedAddCommGroup E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Fixed real bump for the radial cutoff. -/
def cutoffProfile : ContDiffBump (0 : ℝ) :=
  ⟨1, 2, zero_lt_one, one_lt_two⟩

/-- Smooth cutoff from zero on the radius-`R` ball to one beyond radius `2R`. -/
def radialCutoff (R : ℝ) (x : E) : ℝ := 1 - cutoffProfile (R⁻¹ * ‖x‖)

variable {r R : ℝ} {x : E}

theorem radialCutoff_zero (hR : 0 < R) (hx : ‖x‖ ≤ R) : radialCutoff R x = 0 := by
  apply sub_eq_zero.mpr
  symm
  apply cutoffProfile.one_of_mem_closedBall
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_of_nonneg (by positivity)]
  change R⁻¹ * ‖x‖ ≤ 1
  rwa [inv_mul_le_iff₀ hR, mul_one]

theorem radialCutoff_one (hR : 0 < R) (hx : 2 * R ≤ ‖x‖) : radialCutoff R x = 1 := by
  have h : cutoffProfile (R⁻¹ * ‖x‖) = 0 := by
    apply cutoffProfile.zero_of_le_dist
    rw [dist_zero_right, Real.norm_of_nonneg (by positivity)]
    change 2 ≤ R⁻¹ * ‖x‖
    rwa [le_inv_mul_iff₀ hR, mul_comm]
  exact sub_eq_self.mpr h

theorem norm_radialCutoff_le (R : ℝ) (x : E) : ‖radialCutoff R x‖ ≤ 1 := by
  rw [radialCutoff, Real.norm_of_nonneg (sub_nonneg.mpr cutoffProfile.le_one)]
  exact sub_le_self _ cutoffProfile.nonneg

private theorem radialCutoff_zero_near (hR : 0 < R) (hx : ‖x‖ < R) :
    radialCutoff R =ᶠ[𝓝 x] (fun _ ↦ 0) := by
  filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hx)] with y hy
  exact radialCutoff_zero hR (le_of_lt hy)

private theorem radialCutoff_smul_zero_near (f : E → F) (hR : 0 < R) (hx : ‖x‖ < R) :
    (radialCutoff R : E → ℝ) • f =ᶠ[𝓝 x] (fun _ ↦ 0) := by
  filter_upwards [radialCutoff_zero_near hR hx] with y hy
  rw [Pi.smul_apply', hy, zero_smul]

variable [InnerProductSpace ℝ E]

theorem contDiff_radialCutoff (hR : 0 < R) : ContDiff ℝ ∞ (radialCutoff R : E → ℝ) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x = 0
  · exact contDiffAt_const.congr_of_eventuallyEq
      (radialCutoff_zero_near hR (by simpa [hx] using hR))
  have hd : ContDiffAt ℝ ∞ (fun y : E ↦ R⁻¹ * ‖y‖) x :=
    contDiffAt_const.mul (contDiffAt_norm ℝ hx)
  exact contDiffAt_const.sub (cutoffProfile.contDiffAt.comp x hd)

/-- The constant is independent of the radius of the cutoff. -/
theorem norm_fderiv_radialCutoff_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 < R → ∀ x : E, ‖fderiv ℝ (radialCutoff R) x‖ ≤ C / R := by
  have hp : ContDiff ℝ ∞ cutoffProfile := cutoffProfile.contDiff
  obtain ⟨C, hC⟩ := (cutoffProfile.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    (hp.continuous_fderiv (by simp))
  have hC₀ := (norm_nonneg _).trans (hC 0)
  refine ⟨C, hC₀, fun R hR x ↦ ?_⟩
  rcases eq_or_ne x 0 with rfl | hx
  · have heq := radialCutoff_zero_near (x := (0 : E)) hR (by simpa using hR)
    rw [heq.fderiv_eq, fderiv_fun_const, Pi.zero_apply, norm_zero]
    exact div_nonneg hC₀ hR.le
  let f (y : E) := R⁻¹ * ‖y‖
  have hn : DifferentiableAt ℝ (norm : E → ℝ) x :=
    (contDiffAt_norm ℝ (n := ∞) hx).differentiableAt (by simp)
  have hf : ‖fderiv ℝ f x‖ ≤ R⁻¹ := by
    have hu : ‖fderiv ℝ (norm : E → ℝ) x‖ ≤ 1 := by
      simpa using norm_fderiv_le_of_lipschitz ℝ (x₀ := x) lipschitzWith_one_norm
    unfold f
    rw [fderiv_const_mul hn, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) hu
  change ‖fderiv ℝ (fun y ↦ 1 - (cutoffProfile ∘ f) y) x‖ ≤ C / R
  rw [fderiv_const_sub, norm_neg, fderiv_comp x (hp.differentiable (by simp) (f x))
    (show DifferentiableAt ℝ f x from hn.const_mul _), div_eq_mul_inv]
  exact (ContinuousLinearMap.opNorm_comp_le ..).trans
    (mul_le_mul (hC _) hf (norm_nonneg _) hC₀)

variable {f : E → F}

/-- The product is smooth even if the exterior field has no regularity inside
the original ball of radius `r`. -/
theorem contDiff_radialCutoff_smul (hR : 0 < R) (hr : r < R)
    (hf : ContDiffOn ℝ ∞ f {x | r < ‖x‖}) :
    ContDiff ℝ ∞ ((radialCutoff R : E → ℝ) • f) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  rcases lt_or_ge ‖x‖ R with hx | hx
  · exact contDiffAt_const.congr_of_eventuallyEq (radialCutoff_smul_zero_near f hR hx)
  have he : {y : E | r < ‖y‖} ∈ 𝓝 x :=
    continuous_norm.continuousAt (lt_mem_nhds (hr.trans_le hx))
  exact (contDiff_radialCutoff hR).contDiffAt.smul (hf.contDiffAt he)

/-- Since the product agrees with the given function near infinity, its
derivatives inherit exterior bounds. The remaining region is compact. -/
theorem bounded_iteratedFDeriv_radialCutoff_smul [FiniteDimensional ℝ E]
    (hR : 0 < R) (hr : r < R) (hf : ContDiffOn ℝ ∞ f {x | r < ‖x‖})
    (hb : ∀ n : ℕ, ∃ C : ℝ, ∀ᶠ x in cobounded E, ‖iteratedFDeriv ℝ n f x‖ ≤ C) (n : ℕ) :
    ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ n ((radialCutoff R : E → ℝ) • f) x‖ ≤ C := by
  obtain ⟨A, hA⟩ := hb n
  obtain ⟨s, _, hs⟩ := atTop_basis_Ioi.cobounded_of_norm.eventually_iff.mp hA
  have hd := (contDiff_radialCutoff_smul hR hr hf).continuous_iteratedFDeriv (m := n) (by simp)
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : E) (max s (2 * R))).exists_bound_of_continuousOn
    hd.continuousOn
  refine ⟨max A B, fun x ↦ ?_⟩
  rcases le_or_gt ‖x‖ (max s (2 * R)) with hx | hx
  · exact (hB x (by simpa [Metric.mem_closedBall] using hx)).trans (le_max_right _ _)
  have he : (radialCutoff R : E → ℝ) • f =ᶠ[𝓝 x] f := by
    filter_upwards [continuous_norm.continuousAt.eventually
      (lt_mem_nhds (max_lt_iff.mp hx).2)] with y hy
    rw [Pi.smul_apply', radialCutoff_one hR (le_of_lt hy), one_smul]
  rw [(he.iteratedFDeriv ℝ n).eq_of_nhds]
  exact (hs (max_lt_iff.mp hx).1).trans (le_max_left _ _)

variable {V : E → E}

/-- The Cartesian estimate in §2.3 is enough to give both the required
order-by-order bounds and decay of the linearization at infinity. -/
theorem exterior_derivative_bounds_of_log
    (hb : ∃ A : ℝ, ∀ᶠ x in cobounded E, ‖V x‖ ≤ A)
    (hlog : ∀ n : ℕ, 1 ≤ n → ∃ C : ℝ, ∀ᶠ x in cobounded E,
      ‖iteratedFDeriv ℝ n V x‖ ≤ C * ((1 + Real.log ‖x‖) ^ (2 * n + 3) / ‖x‖)) :
    (∀ n : ℕ, ∃ C : ℝ, ∀ᶠ x in cobounded E, ‖iteratedFDeriv ℝ n V x‖ ≤ C) ∧
      Tendsto (fderiv ℝ V) (cobounded E) (𝓝 0) := by
  have hlim (n : ℕ) (hn : 1 ≤ n) :
      Tendsto (fun x ↦ ‖iteratedFDeriv ℝ n V x‖) (cobounded E) (𝓝 0) := by
    obtain ⟨C, hC⟩ := hlog n hn
    have hp : Tendsto (fun t : ℝ ↦ (1 + Real.log t) ^ (2 * n + 3) / t) atTop (𝓝 0) := by
      have h := Real.tendsto_pow_log_div_mul_add_atTop (Real.exp 1)⁻¹ 0 (2 * n + 3)
        (by positivity)
      refine (h.comp (Tendsto.const_mul_atTop (Real.exp_pos 1) tendsto_id)).congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      simp [Real.log_mul (Real.exp_pos 1).ne' ht.ne', inv_mul_cancel_left₀]
    apply squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hC
    simpa using (hp.comp (tendsto_norm_cobounded_atTop (E := E))).const_mul C
  constructor
  · rintro (_ | n)
    · simpa only [norm_iteratedFDeriv_zero] using hb
    exact ⟨1, (hlim (n + 1) (by omega)).eventually (ge_mem_nhds zero_lt_one)⟩
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [norm_iteratedFDeriv_one] using hlim 1 le_rfl

/-- The product rule combines the uniform `C / R` estimate with boundedness
of `V` and decay of its first derivative at infinity. -/
theorem eventually_uniformly_small_fderiv_radialCutoff_smul
    (hV : ContDiffOn ℝ ∞ V {x | r < ‖x‖})
    (hb : ∃ A : ℝ, ∀ᶠ x in cobounded E, ‖V x‖ ≤ A)
    (hd : Tendsto (fderiv ℝ V) (cobounded E) (𝓝 0)) :
    ∀ᶠ R : ℝ in atTop, ∀ x, ‖fderiv ℝ ((radialCutoff R : E → ℝ) • V) x‖ ≤ 1 / 4 := by
  obtain ⟨C, hC₀, hC⟩ := norm_fderiv_radialCutoff_le (E := E)
  obtain ⟨A, hA⟩ := hb
  have hε : ∀ᶠ x in cobounded E, ‖fderiv ℝ V x‖ < 1 / 8 :=
    hd.norm.eventually (gt_mem_nhds (by norm_num))
  obtain ⟨s, _, hs⟩ := atTop_basis_Ioi.cobounded_of_norm.eventually_iff.mp (hA.and hε)
  filter_upwards [eventually_gt_atTop 0, eventually_gt_atTop r, eventually_gt_atTop s,
    eventually_gt_atTop (8 * C * A)] with R hR hr hsR hRA
  intro x
  rcases lt_or_ge ‖x‖ R with hx | hx
  · have he := radialCutoff_smul_zero_near V hR hx
    rw [he.fderiv_eq, fderiv_fun_const, Pi.zero_apply, norm_zero]
    norm_num
  have he : {y : E | r < ‖y‖} ∈ 𝓝 x :=
    continuous_norm.continuousAt (lt_mem_nhds (hr.trans_le hx))
  obtain ⟨hAx, hdx⟩ := hs (x := x) (hsR.trans_le hx)
  have hc := (contDiff_radialCutoff (E := E) hR).differentiable (by simp) x
  have hv := (hV.contDiffAt he).differentiableAt (by simp)
  rw [fderiv_smul hc hv]
  refine (norm_add_le ..).trans ?_
  rw [norm_smul, ContinuousLinearMap.norm_smulRight_apply]
  have h₁ := (mul_le_of_le_one_left (norm_nonneg _) (norm_radialCutoff_le R x)).trans_lt hdx
  have h₂ : ‖fderiv ℝ (radialCutoff R) x‖ * ‖V x‖ < 1 / 8 := by
    refine (mul_le_mul (hC R hR x) hAx (norm_nonneg _) (div_nonneg hC₀ hR.le)).trans_lt ?_
    rw [div_mul_eq_mul_div, div_lt_div_iff₀ hR (by norm_num)]
    linarith only [hRA]
  linarith only [h₁, h₂]

/-- In particular, the derivative meets the contraction threshold in §2.3. -/
theorem eventually_small_fderiv_radialCutoff_smul
    (hV : ContDiffOn ℝ ∞ V {x | r < ‖x‖})
    (hb : ∃ A : ℝ, ∀ᶠ x in cobounded E, ‖V x‖ ≤ A)
    (hd : Tendsto (fderiv ℝ V) (cobounded E) (𝓝 0)) :
    ∀ᶠ R : ℝ in atTop, ∀ x, ‖fderiv ℝ ((radialCutoff R : E → ℝ) • V) x‖ < 1 / 2 := by
  filter_upwards [eventually_uniformly_small_fderiv_radialCutoff_smul hV hb hd] with R hR
  exact fun x ↦ (hR x).trans_lt (by norm_num)

/-- The state coefficient from §2.3, starting with the uncut exterior fields.
The order-dependent bounds need only hold near infinity. For every sufficiently
large cutoff radius the coefficient agrees with the prescribed data on and
outside the sphere of twice that radius. -/
theorem eventually_exists_smoothBounded_coeff [FiniteDimensional ℝ E] {B : E → F}
    (hV : ContDiffOn ℝ ∞ V {x | r < ‖x‖})
    (hVb : ∀ n : ℕ, ∃ C : ℝ, ∀ᶠ x in cobounded E, ‖iteratedFDeriv ℝ n V x‖ ≤ C)
    (hd : Tendsto (fderiv ℝ V) (cobounded E) (𝓝 0))
    (hB : ContDiffOn ℝ ∞ B {x | r < ‖x‖})
    (hBb : ∀ n : ℕ, ∃ C : ℝ, ∀ᶠ x in cobounded E, ‖iteratedFDeriv ℝ n B x‖ ≤ C) :
    ∀ᶠ R : ℝ in atTop, ∃ g : E → F, ContDiff ℝ ∞ g ∧
      (∀ n : ℕ, ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ n g x‖ ≤ C) ∧
      ∀ x, 2 * R ≤ ‖x‖ → g (x + V x) = B x := by
  have h0 : ∃ A : ℝ, ∀ᶠ x in cobounded E, ‖V x‖ ≤ A := by
    simpa only [norm_iteratedFDeriv_zero] using hVb 0
  filter_upwards [eventually_gt_atTop 0, eventually_gt_atTop r,
    eventually_small_fderiv_radialCutoff_smul hV h0 hd] with R hR hr hsmall
  obtain ⟨g, hg, hgb, he⟩ := exists_smoothBounded_coeff
    (contDiff_radialCutoff_smul hR hr hV) (fun x ↦ (hsmall x).le)
    (fun n _ ↦ bounded_iteratedFDeriv_radialCutoff_smul hR hr hV hVb n)
    (contDiff_radialCutoff_smul hR hr hB)
    (bounded_iteratedFDeriv_radialCutoff_smul hR hr hB hBb)
  refine ⟨g, hg, hgb, fun x hx ↦ ?_⟩
  simpa only [Pi.smul_apply', radialCutoff_one hR hx, one_smul] using he x

end GPAM
