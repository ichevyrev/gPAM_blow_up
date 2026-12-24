module

public import GPAM.LocalKernel
public import GPAM.WaveKernel

/-! # Changing the smooth remainder outside an observation interval

The driver has compact time support, so the kernel is needed only up to a
finite time to determine the potential through any fixed observation time.
Taking that time beyond the driver's support preserves the raw product globally.
-/

@[expose] public section
noncomputable section

open Real Set Filter Topology MeasureTheory
open scoped ContDiff

namespace GPAM.Six
open Negative Osc

variable {K L ξ : Field} {d : Data} {B S : ℝ}

theorem conv_sameBelow (hb : ∀ t, B < |t| → ξ t = 0)
    (he : ∀ t ≤ S + B, L t = K t) (t : ℝ) (ht : t ≤ S) :
    conv L ξ t = conv K ξ t := by
  refine funext fun x ↦ setIntegral_congr_fun (MeasurableSet.univ.prod measurableSet_Icc)
    (fun p _ ↦ ?_)
  rcases le_or_gt |p.1| B with hp | hp
  · rw [he _ (by linarith [neg_le_abs p.1])]
  · simp [hb _ hp]

theorem global_conv_smooth (hK : Remainder K) (hξ : BandKernel ξ) :
    ContDiff ℝ ∞ (conv K ξ).uncurry := by
  obtain ⟨B, hb⟩ := hξ.band
  refine contDiff_iff_contDiffAt.mpr fun p ↦ ?_
  obtain ⟨L, hL, _, he⟩ := hK.cut (p.1 + 1 + B)
  refine (conv_band hL hξ).smooth.contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [continuousAt_fst.eventually (gt_mem_nhds (lt_add_one p.1))] with q hq
  exact congrFun (conv_sameBelow hb he q.1 (le_of_lt hq)).symm q.2

theorem global_conv_periodic (hK : Remainder K) (ξ : Field) (t : ℝ) :
    Function.Periodic (conv K ξ t) (2 * π) := fun x ↦ by
  simp only [conv, add_sub_right_comm x (2 * π), hK.periodic _ _]

private theorem replace_conv (h : CanonicalLift L ξ d)
    (hc : ContDiff ℝ ∞ (conv L ξ - conv K ξ).uncurry)
    (hp : ∀ t, Function.Periodic ((conv L ξ - conv K ξ) t) (2 * π))
    (hb : ∀ t, B < |t| → ξ t = 0) (hs : B ≤ S)
    (he : ∀ t ≤ S + B, L t = K t) :
    ∃ e, CanonicalLift K ξ e ∧ SameBelow S e d := by
  let Q := d.Q + (conv L ξ - conv K ξ)
  have hQ (t : ℝ) (ht : t ≤ S) : Q t = d.Q t := by
    simp [Q, conv_sameBelow hb he t ht]
  have hprod : Q * ξ = d.Q * ξ := by
    refine funext fun t ↦ ?_
    rcases le_or_gt t S with ht | ht
    · simp [hQ t ht]
    · simp [hb t ((hs.trans_lt ht).trans_le (le_abs_self t))]
  obtain ⟨P, b, hP, hpP, hz, hheat, havg, hq⟩ := h.integration
  refine ⟨canonical ξ Q,
    ⟨h.smooth, h.potential.add hc, fun t ↦ (h.periodic t).add (hp t),
      ⟨P, b, hP, hpP, hz, hheat, havg, ?_⟩, rfl⟩, ?_⟩
  · simp only [canonical, Q, hq, sub_add_sub_cancel]
  rw [h.lift]
  exact ⟨rfl, rfl, congrArg inducedDistribution hprod, hQ⟩

/-- Restore the global remainder, keeping all raw distributions and the
potential through time `S`. -/
theorem change_canonical (hK : Remainder K) (hL : BandKernel L)
    (hb : ∀ t, B < |t| → ξ t = 0) (hs : B ≤ S) (he : ∀ t ≤ S + B, L t = K t)
    (h : CanonicalLift L ξ d) :
    ∃ e, CanonicalLift K ξ e ∧ SameBelow S e d :=
  replace_conv h ((conv_band hL h.smooth).smooth.sub (global_conv_smooth hK h.smooth))
    (fun t ↦ ((conv_band hL h.smooth).periodic t).sub (global_conv_periodic hK ξ t)) hb hs he

end GPAM.Six
