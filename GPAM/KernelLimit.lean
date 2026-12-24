module

public import GPAM.SixModel
import GPAM.WeakPotential

/-!
# The heat remainder at the limiting driver

The spatial primitive W converges uniformly through the explosion time.
Consequently convolution of the limiting noise −∂ₓ²W with a smooth periodic
kernel is given by moving both derivatives onto the kernel. This identifies
the integrated column of the limiting model on the whole space-time cover.
-/

public section
noncomputable section

open Real Filter Set Topology

namespace GPAM

theorem spatialPotential_of_le (F : ℝ → ℝ) {T t : ℝ} (ht : T ≤ t) (x : ℝ) :
    spatialPotential F T t x = 0 := by
  have hn : logRadius T t ≤ 0 := by
    rw [logRadius_eq]
    exact div_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr (sub_nonpos.mpr ht))
      (Real.log_nonneg one_le_two)
  simp [spatialPotential, Nat.ceil_eq_zero.mpr hn, potential, waves, Finset.Icc_eq_empty_of_lt]

namespace RealBump

variable {F f c : ℝ → ℝ} {K : ℝ → ℝ → ℝ} (h : RealBump F f c)
include h

theorem tendsto_truncPotential (T t x : ℝ) :
    Tendsto (fun n => truncPotential F n T t x) atTop (𝓝 (spatialPotential F T t x)) := by
  refine tendsto_const_nhds.congr' ?_
  rcases lt_or_ge t T with ht | ht
  · filter_upwards [h.eventually_truncations_eq_past ht] with n hn
    exact congrFun (hn t le_rfl).2.1.symm x
  · filter_upwards with n
    exact (spatialPotential_of_le F ht x).trans (truncPotential_of_le F n ht x).symm

theorem holderLimit_spatialPotential (T : ℝ) :
    holderLimit (fun n => truncPotential F n T) = spatialPotential F T :=
  funext fun t => funext fun x => (h.tendsto_truncPotential T t x).limUnder_eq

theorem spatialPotential_error {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ T t x, |truncPotential F n T t x - spatialPotential F T t x| ≤ ε := by
  obtain ⟨J,hJ⟩ := h.holder_truncPotential_limit (p := 5/4) (by norm_num) (by norm_num) hε
  filter_upwards [eventually_ge_atTop J] with n hn T t x
  rw [← h.holderLimit_spatialPotential]
  exact (hJ T n hn).bound t x

theorem continuous_spatialPotential (T : ℝ) : Continuous (spatialPotential F T).uncurry := by
  obtain ⟨C,_,hb⟩ := h.holder_truncPotential (p := 5/4) (by norm_num) (by norm_num)
  have hc : ParabolicHolder (spatialPotential F T) (2 - 5/4) C :=
    ParabolicHolder.of_tendsto (h.tendsto_truncPotential T) (Eventually.of_forall (hb T))
  exact Six.continuous_potential (by norm_num) hc

theorem tendsto_spatialPotential_distribution (T : ℝ) :
    Tendsto (fun n => inducedDistribution (truncPotential F n T)) atTop
      (𝓝 (inducedDistribution (spatialPotential F T))) := by
  obtain ⟨C,hC,hb⟩ := h.holder_truncPotential (p := 5/4) (by norm_num) (by norm_num)
  have hl : ParabolicHolder (spatialPotential F T) (2 - 5/4) C :=
    ParabolicHolder.of_tendsto (h.tendsto_truncPotential T) (Eventually.of_forall (hb T))
  have hc (n : ℕ) := (h.smooth_truncPotential n T).continuous
  have hd := h.continuous_spatialPotential T
  rw [← tendsto_sub_nhds_zero_iff]
  simp_rw [← inducedDistribution_sub (hc _) hd]
  apply Six.tendsto_distribution_zero (u := fun n => truncPotential F n T - spatialPotential F T)
    (fun n => (hc n).sub hd) (show 0 ≤ C + C by positivity)
  · intro n t x
    exact (abs_sub ..).trans (add_le_add ((hb T n).bound t x) (hl.bound t x))
  intro ε hε
  filter_upwards [h.spatialPotential_error hε] with n hn
  exact hn T

theorem spatialPotential_outside_band {T t : ℝ}
    (ht : t - T ∉ Icc (-(log 2)⁻¹) 0) (x : ℝ) : spatialPotential F T t x = 0 :=
  tendsto_nhds_unique (h.tendsto_truncPotential T t x)
    (tendsto_const_nhds.congr fun n => (truncations_outside_band F f c n ht x).2.1.symm)

/-- The driver is −∂ₓ²W as a distribution on the whole plane, with no
extra distribution supported at the explosion time. -/
theorem noise_eq_neg_dxx (T : ℝ) (φ : PlaneTest) :
    noiseDistribution f T φ = -inducedDistribution (spatialPotential F T)
      (PlaneTest.dx (PlaneTest.dx φ)) := by
  have he (ψ : PlaneTest) : Continuous (fun d : PlaneDistribution => d ψ) := continuous_eval_const _
  have hξ := ((he φ).tendsto _).comp (h.tendsto_distributions T).1
  have hW := ((he (PlaneTest.dx (PlaneTest.dx φ))).tendsto _).comp
    (h.tendsto_spatialPotential_distribution T)
  exact tendsto_nhds_unique (hξ.congr fun n => induced_dx_dx (h.smooth_truncPotential n T)
    (h.smooth_truncNoise n T).continuous (fun t x => (h.truncNoise_eq n T t x).symm) φ) hW.neg

/-- Uniform convergence of the primitives passes through convolution. -/
theorem tendsto_kernelConv_potential (hK : BandKernel K) (T t x : ℝ) :
    Tendsto (fun n => kernelConv K (truncPotential F n T) T t x) atTop
      (𝓝 (kernelConv K (spatialPotential F T) T t x)) := by
  obtain ⟨C,hC,hb⟩ := hK.conv_bound
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hη := div_pos (half_pos hε) hC
  filter_upwards [h.spatialPotential_error hη] with n hn
  have he := hb (u := truncPotential F n T - spatialPotential F T) hη (hn T) T t x
  rw [kernelConv_sub hK.smooth.continuous (h.smooth_truncPotential n T).continuous
    (h.continuous_spatialPotential T), Pi.sub_apply, Pi.sub_apply, mul_div_cancel₀ _ hC.ne'] at he
  rw [Real.dist_eq]
  exact he.trans_lt (half_lt_self hε)

/-- The integrated column for the singular kernel equals the causal heat
potential minus the smooth remainder applied to ξ = −∂ₓ²W. -/
theorem adjustedLimit_eq (hK : BandKernel K) (T : ℝ) :
    (Negative.adjustedLimit F f c K T).Q = holderLimit (fun n => heatPotential F n T) +
      kernelConv (kernelDx (kernelDx K)) (spatialPotential F T) T := by
  funext t x
  apply tendsto_nhds_unique (Negative.adjusted_tendsto h hK T t x)
  simp only [adjustedPotential, Pi.sub_apply, Pi.add_apply, h.kernelConv_noise hK,
    Pi.neg_apply, sub_neg_eq_add]
  exact (h.tendsto_heatPotential T t x).add (h.tendsto_kernelConv_potential hK.dx.dx T t x)

end RealBump
end GPAM
