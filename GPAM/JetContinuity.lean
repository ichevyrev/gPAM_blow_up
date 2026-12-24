module

public import GPAM.SixJets
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Continuity of the leading coefficient

At a positive time the boundary weight stays away from zero. The first
modelled increment bound then forces the leading coefficient to approach
its re-expansion at the base point. Continuity at zero is a trace condition.
-/

public section

open Set Real Filter Topology
namespace GPAM.Six
open Negative

variable {β γ η T : ℝ} {U : Jet} {Q : Field}

theorem Modelled.continuousAt (hU : Modelled U Q β γ η T) (hr : Range β γ η)
    (hQ : Continuous Q.uncurry) {s y : ℝ} (hs : s ∈ Ioo 0 T) :
    ContinuousAt U.u.uncurry (s, y) := by
  obtain ⟨S,hsS,hST⟩ := exists_between hs.2
  obtain ⟨R,hyR⟩ := exists_gt |y|
  have hy := abs_lt.mp hyR
  obtain ⟨C,_,hC⟩ := hU S hST R
  let d (p : Point) := parabolicDist p.1 p.2 s y
  let r (p : Point) := min (radius p.1) (radius s)
  have hd : Continuous d := by unfold d parabolicDist; fun_prop
  have hw : Continuous r := by unfold r radius; fun_prop
  have hd0 : d (s,y) = 0 := by simp [d, parabolicDist]
  have hw0 : 0 < r (s,y) := by
    have := hs.1
    unfold r radius
    positivity
  have hg : 0 < γ := by linarith [hr.lower,hr.regularity]
  have hlim : Tendsto (fun p => C * d p ^ γ / r p ^ (γ-η)) (𝓝 (s,y)) (𝓝 0) := by
    have hnum := (hd.continuousAt (x := (s,y))).rpow_const (Or.inr hg.le)
    have hden := (hw.continuousAt (x := (s,y))).rpow_const (p := γ-η) (Or.inl hw0.ne')
    have h := (continuousAt_const (y := C) |>.mul hnum).div hden
      (rpow_pos_of_pos hw0 _).ne'
    simpa [Pi.div_def, Pi.mul_def, hd0, zero_rpow hg.ne'] using h.tendsto
  let v (p : Point) := U.expand Q s y p.1 p.2
  have hdiff : Tendsto (fun p => U.u.uncurry p - v p) (𝓝 (s,y)) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hlim
    have ht : ∀ᶠ p : Point in 𝓝 (s,y), p.1 ∈ Ioo 0 S :=
      continuous_fst.continuousAt.eventually (Ioo_mem_nhds hs.1 hsS)
    have hx : ∀ᶠ p : Point in 𝓝 (s,y), p.2 ∈ Ioo (-R) R :=
      continuous_snd.continuousAt.eventually (Ioo_mem_nhds hy.1 hy.2)
    have hdr : ∀ᶠ p in 𝓝 (s,y), d p < r p :=
      (isOpen_lt hd hw).mem_nhds (hd0.trans_lt hw0)
    filter_upwards [ht,hx,hdr] with p ht' hx' hdr'
    have hw' : 0 < r p := lt_of_le_of_lt (parabolicDist_nonneg ..) hdr'
    rw [le_div_iff₀' (rpow_pos_of_pos hw' _)]
    exact (hC.increments p.1 ⟨ht'.1, ht'.2.le⟩ p.2 ⟨hx'.1.le,hx'.2.le⟩
      s ⟨hs.1, hsS.le⟩ y ⟨hy.1.le,hy.2.le⟩ hdr'.le).1
  have hv : Continuous v :=
    (continuous_const.add ((hQ.sub continuous_const).smul continuous_const)).add
      ((continuous_snd.sub continuous_const).smul continuous_const)
  simpa [ContinuousAt, v, Jet.expand] using hdiff.add (hv.tendsto (s,y))

theorem Modelled.continuous (hU : Modelled U Q β γ η T) (hr : Range β γ η)
    (hQ : Continuous Q.uncurry)
    (h0 : ∀ x, ContinuousWithinAt U.u.uncurry {p | p.1 ∈ Ico 0 T} (0,x)) :
    ContinuousOn U.u.uncurry {p | p.1 ∈ Ico 0 T} := by
  rintro ⟨t,x⟩ ht
  change t ∈ Ico 0 T at ht
  rcases ht.1.eq_or_lt with rfl | ht'
  · exact h0 x
  · exact (hU.continuousAt hr hQ ⟨ht',ht.2⟩).continuousWithinAt

end GPAM.Six
