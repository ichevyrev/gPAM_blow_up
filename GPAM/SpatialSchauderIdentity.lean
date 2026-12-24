module

public import GPAM.SpatialSchauder
public import GPAM.NestedColumn

/-!
# The operator identity for the smoother difference

Write the singular convolution as the Gaussian heat potential minus
the fixed smooth remainder. The latter is allowed to be noncompact.
Localisation in lag is used only to justify convolution identities.
-/

@[expose] public section
noncomputable section

open Real Set Filter Topology MeasureTheory
open scoped ContDiff
namespace GPAM.Six
open Negative Osc

variable {F f c : ℝ → ℝ} {β : ℝ} {K u v : Field}

theorem Remainder.conv_add (hK : Remainder K) (hu : BandKernel u) (hv : BandKernel v) :
    conv K (u+v) = conv K u + conv K v := by
  obtain ⟨B,hB⟩ := hu.band
  obtain ⟨C,hC⟩ := hv.band
  obtain ⟨D,hD⟩ := (hu.add hv).band
  funext t
  obtain ⟨L,hL,_,he⟩ := hK.cut (t+max (max B C) D)
  have he' : ∀ s ≤ t + max B C, L s = K s :=
    fun s hs => he s (hs.trans (add_le_add_right (le_max_left ..) _))
  rw [← conv_sameBelow hD (fun s hs =>
    he s (hs.trans (add_le_add_right (le_max_right ..) _))) t le_rfl,
    Osc.conv_add hL hu hv, Pi.add_apply, Pi.add_apply,
    conv_sameBelow hB (fun s hs => he' s (hs.trans (add_le_add_right (le_max_left ..) _))) t le_rfl,
    conv_sameBelow hC (fun s hs => he' s (hs.trans (add_le_add_right (le_max_right ..) _))) t le_rfl]

theorem Remainder.conv_heat (hK : Remainder K) (hu : BandKernel u) :
    conv K (scalarHeat u) = conv (scalarHeat K) u := by
  obtain ⟨B,hB⟩ := hu.band
  obtain ⟨C,hC⟩ := hu.heat.band
  funext t
  obtain ⟨L,hL,_,he⟩ := hK.cut (t + max B C + 1)
  have hh : ∀ s ≤ t+B, scalarHeat L s = scalarHeat K s := by
    intro s hs
    have hs' : s < t + max B C + 1 :=
      (hs.trans (add_le_add_right (le_max_left ..) _)).trans_lt (lt_add_one _)
    have h := fun r (hr : r < t + max B C + 1) => he r hr.le
    change (mixed [.time] L - mixed [.space,.space] L) s =
      (mixed [.time] K - mixed [.space,.space] K) s
    simp only [Pi.sub_apply, mixed_agree h _ s hs']
  rw [← conv_sameBelow hC (fun s hs => he s
    ((hs.trans (add_le_add_right (le_max_right ..) _)).trans (lt_add_one _).le)) t le_rfl,
    Osc.conv_heat hL hu, conv_sameBelow hB hh t le_rfl]

theorem Remainder.conv_primitive (hK : Remainder K) (h : RealBump F f c) (T : ℝ) (n : ℕ) :
    conv K (truncPotential F n T) = kernelConv K (truncPotential F n T) T := by
  have hu := (h.truncation_bandKernels n T).2.1
  obtain ⟨B,hb⟩ := hu.band
  funext t
  obtain ⟨L,hL,_,he⟩ := hK.cut (max (t+B) (t-T+(log 2)⁻¹))
  rw [← conv_sameBelow hb (fun s hs => he s (hs.trans (le_max_left ..))) t le_rfl,
    conv_eq_kernelConv hL hu (T := T) (fun s hs x => (truncations_outside_band F f c n hs x).2.1)]
  funext x
  refine setIntegral_congr_fun compact_sourceBand.measurableSet fun y hy => ?_
  rw [he _ (le_trans (by linarith [hy.1.1] : t-(T+y.1) ≤ t-T+(log 2)⁻¹) (le_max_right ..))]

theorem truncation_source (h : RealBump F f c) (T : ℝ) (n : ℕ) :
    truncNoise f n T + kernelDt (truncPotential F n T) = scalarHeat (truncPotential F n T) := by
  funext t x
  simp only [Pi.add_apply, h.truncNoise_eq, kernelDt, scalarHeat]
  ring

/-- The identity Yᴺ = −K∗∂ₜWᴺ − (L K̂)∗Wᴺ from Proposition 3.2,
where the Lean variable K is the smooth remainder K̂. -/
theorem difference_identity (h : RealBump F f c) (hK : Remainder K) (T : ℝ) (n : ℕ) :
    smoothDifference F f K T n =
      -smoothPotential K (kernelDt (truncPotential F n T)) -
        kernelConv (scalarHeat K) (truncPotential F n T) T := by
  obtain ⟨hξ,hw,_⟩ := h.truncation_bandKernels n T
  have ha := gaussian_add hξ hw.dt
  rw [truncation_source h, gaussian_left hw] at ha
  have hc := hK.conv_add hξ hw.dt
  rw [truncation_source h,hK.conv_heat hw,hK.heat.conv_primitive h] at hc
  rw [smoothDifference, ← truncation_potential h hK]
  unfold smoothPotential
  nth_rw 1 [ha]
  rw [hc]
  abel

/-- The singular convolution of the time derivative of Wᴺ gains two
orders. The proof uses the heat equation and spatial Fourier estimates at
these specific sources, without assuming an abstract Schauder estimate. -/
theorem singular_dt_convergence (h : RealBump F f c) (hK : Remainder K)
    (hk : BoundedPartials K) (T : ℝ) (hb : 1 < β) (hb' : β < 4/3) :
    SchauderConvergence (fun n => smoothPotential K (kernelDt (truncPotential F n T)))
      (-((adjustedLimit F f c K T).Q - spatialPotential F T) -
        kernelConv (scalarHeat K) (spatialPotential F T) T) (2-β) := by
  let V (n : ℕ) := kernelConv (scalarHeat K) (truncPotential F n T) T
  have he (n : ℕ) : smoothPotential K (kernelDt (truncPotential F n T)) =
      -smoothDifference F f K T n - V n := by
    rw [difference_identity h hK]
    unfold V
    abel
  have hs (n : ℕ) : ContDiff ℝ ∞ (V n).uncurry :=
    smooth_kernelConv hK.heat.smooth (h.smooth_truncPotential n T).continuous T
  have hc := hK.heat.conv_convergence (hk.heat hK) h T hb hb'
  simp_rw [he]
  refine .of_mixed (fun n => (smooth_difference h hK T n).neg.sub (hs n)) ?_ ?_
  · intro t x
    exact ((difference_convergence h hK hk T hb hb').value.pointwise t x).neg.sub
      ((hc []).pointwise t x)
  intro q hq
  obtain ⟨U,hU⟩ := adjusted_correction h hK hk T hb hb' q hq
  have hm (n : ℕ) : mixed q (-smoothDifference F f K T n - V n) =
      -mixed q (smoothDifference F f K T n) + -mixed q (V n) := by
    have hu : ContDiff ℝ ∞ (-smoothDifference F f K T n).uncurry :=
      (smooth_difference h hK T n).neg
    rw [mixed_sub_smooth hu (hs n), mixed_neg, sub_eq_add_neg]
  simp_rw [hm]
  exact ⟨_,hU.neg.add (hc q).neg⟩

end GPAM.Six
