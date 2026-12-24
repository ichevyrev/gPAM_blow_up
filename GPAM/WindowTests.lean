module

public import GPAM.SixTests
public import GPAM.JetComposition
public import GPAM.SixPeriodic
public import GPAM.StripBounds

/-!
# Local estimates and reconstruction on smooth windows

A closed window keeps the upper endpoint in the weighted estimates.
The usual test-function estimates apply in the interior. Pointwise
reconstruction also holds right up to the last time.
-/

@[expose] public section
noncomputable section

open Set Real Filter Topology
open scoped ContDiff
namespace GPAM.Six
open Negative

variable {β γ η T S : ℝ} {d : Data} {ξ C Q : Field} {U V : Jet} {g : ℂ → ℂ}
  {a : ℝ → ℂ} {w : State}

theorem Solves.periodic (hd : PeriodicModel d) (hu : Solves d g a β γ η T U) :
    ∀ t ∈ Ioo 0 T, Function.Periodic (U.h t) (2*π) ∧ Function.Periodic (U.a t) (2*π) := by
  have he := hu.agree_lift (u := U.u) (fun _ _ => rfl)
  obtain ⟨_,_,hs⟩ := hu
  intro t ht
  have hp := hs.periodic t (Ioo_subset_Ico_self ht)
  rw [(he.2 t ht).1,(he.2 t ht).2]
  constructor <;> intro x <;> simp only [lift,hp x,deriv_periodic hp x,periodic_real_deriv (hd.potential t) x]

/-- The product re-expansion entry on each strip supplies the only
model estimate used in composition. -/
theorem Modelled.forcing_local (hu : Modelled U d.Q β γ η T) (hr : Range β γ η)
    (hd : ∀ R, StripBounds R d β) (hg : ContDiff ℝ ∞ g) :
    Modelled (force g U) d.Q β γ η T := by
  intro S hS
  apply ClosedModelled.forcing (hu S hS) hr _ hg
  intro R
  obtain ⟨B,hB,h⟩ := (hd S).reexpansion
  refine ⟨B,hB.le,fun t ht x _ s hs y _ _ => ?_⟩
  have hi {t : ℝ} (ht : t ∈ Ioc 0 S) : |t| ≤ S := (abs_of_pos ht.1).trans_le ht.2
  simpa only [entry,degree,show 2-2*β - -β = 2-β by ring] using
    h (t,x) (s,y) .product (hi ht) (hi hs)

/-- At the terminal time the increments imply continuity from the left.
No spatial derivative or continuity of the jet is assumed. -/
theorem ClosedModelled.continuous (hv : ClosedModelled V Q β γ η T) (hr : Range β γ η)
    (hq : ContinuousOn Q.uncurry {z | z.1 ∈ Ioc 0 T}) :
    ContinuousOn V.u.uncurry {z | z.1 ∈ Ioc 0 T} ∧
    ContinuousOn V.h.uncurry {z | z.1 ∈ Ioc 0 T} ∧
    ContinuousOn V.a.uncurry {z | z.1 ∈ Ioc 0 T} := by
  let D := {z : Point | z.1 ∈ Ioc 0 T}
  suffices hh : ∀ p ∈ D, ContinuousWithinAt V.u.uncurry D p ∧
      ContinuousWithinAt V.h.uncurry D p ∧ ContinuousWithinAt V.a.uncurry D p from
    ⟨fun p hp => (hh p hp).1,fun p hp => (hh p hp).2.1,fun p hp => (hh p hp).2.2⟩
  rintro ⟨s,y⟩ hs
  change s ∈ Ioc 0 T at hs
  obtain ⟨R,hyR⟩ := exists_gt |y|
  have hy := abs_lt.mp hyR
  obtain ⟨B,_,hB⟩ := hv R
  let d (p : Point) := parabolicDist p.1 p.2 s y
  let r (p : Point) := min (radius p.1) (radius s)
  have hd : Continuous d := by unfold d parabolicDist; fun_prop
  have hw : Continuous r := by unfold r radius; fun_prop
  have hd0 : d (s,y) = 0 := by simp [d, parabolicDist]
  have hw0 : 0 < r (s,y) := by
    have := hs.1
    unfold r radius
    positivity
  have inc {f : Point → ℂ} {p : ℝ} (hp : 0 < p)
      (he : ∀ t ∈ Ioc 0 T, ∀ x ∈ Icc (-R) R, d (t,x) ≤ r (t,x) →
        r (t,x) ^ (γ-η) * ‖f (t,x)‖ ≤ B * d (t,x) ^ p) :
      Tendsto f (𝓝[D] (s,y)) (𝓝 0) := by
    have hlim : Tendsto (fun q => B * d q ^ p / r q ^ (γ-η)) (𝓝 (s,y)) (𝓝 0) := by
      have hnum := (hd.continuousAt (x := (s,y))).rpow_const (Or.inr hp.le)
      have hden := (hw.continuousAt (x := (s,y))).rpow_const (p := γ-η) (Or.inl hw0.ne')
      have h := (continuousAt_const (y := B) |>.mul hnum).div hden
        (rpow_pos_of_pos hw0 _).ne'
      simpa [Pi.div_def, Pi.mul_def, hd0, zero_rpow hp.ne'] using h.tendsto
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ (hlim.mono_left nhdsWithin_le_nhds)
    have hx : ∀ᶠ q : Point in 𝓝 (s,y), q.2 ∈ Ioo (-R) R :=
      continuous_snd.continuousAt.eventually (Ioo_mem_nhds hy.1 hy.2)
    have hdr : ∀ᶠ q in 𝓝 (s,y), d q < r q :=
      (isOpen_lt hd hw).mem_nhds (hd0.trans_lt hw0)
    filter_upwards [self_mem_nhdsWithin, hx.filter_mono nhdsWithin_le_nhds,
      hdr.filter_mono nhdsWithin_le_nhds] with q ht' hx' hdr'
    have hw' : 0 < r q := lt_of_le_of_lt (parabolicDist_nonneg ..) hdr'
    rw [le_div_iff₀' (rpow_pos_of_pos hw' _)]
    exact he q.1 ht' q.2 (Ioo_subset_Icc_self hx') hdr'.le
  have hi (t : ℝ) (ht : t ∈ Ioc 0 T) (x : ℝ) (hx : x ∈ Icc (-R) R) :=
    hB.increments t ht x hx s hs y ⟨hy.1.le,hy.2.le⟩
  have hg := hr.regularity
  have hb := hr.lower
  refine ⟨?_,?_,?_⟩
  · let v (p : Point) := V.expand Q s y p.1 p.2
    have hdiff : Tendsto (fun p => V.u.uncurry p - v p) (𝓝[D] (s,y)) (𝓝 0) :=
      inc (p := γ) (by linarith) fun t ht x hx h => (hi t ht x hx h).1
    have hc : ContinuousOn v D :=
      (continuousOn_const.add ((hq.sub continuousOn_const).smul continuousOn_const)).add
        ((continuous_snd.continuousOn.sub continuousOn_const).smul continuousOn_const)
    simpa [ContinuousWithinAt,v, Jet.expand] using hdiff.add (hc (s,y) hs)
  · rw [ContinuousWithinAt,tendsto_iff_norm_sub_tendsto_zero,← tendsto_zero_iff_norm_tendsto_zero]
    exact inc (p := γ-(2-β)) (by linarith) fun t ht x hx h => (hi t ht x hx h).2.1
  · rw [ContinuousWithinAt,tendsto_iff_norm_sub_tendsto_zero,← tendsto_zero_iff_norm_tendsto_zero]
    exact inc (p := γ-1) (by linarith) fun t ht x hx h => (hi t ht x hx h).2.2

/-- Forcing reconstruction on every positive subcylinder, up to and
including the final time. -/
def ClosedReconstructs (V : Jet) (ξ C Q : Field) (δ T : ℝ) (w : State) : Prop :=
  ∀ b : ℝ, 0 < b → b ≤ T → ∀ R : ℝ, ∃ A : ℝ, 0 < A ∧
    ∀ t ∈ Icc b T, ∀ x ∈ Icc (-R) R, ∀ s ∈ Icc b T, ∀ y ∈ Icc (-R) R,
      parabolicDist t x s y ≤ min (radius t) (radius s) →
      ‖w t x - V.evalForcing ξ C Q s y t x‖ ≤ A * parabolicDist t x s y ^ δ

theorem ClosedReconstructs.unique (h : ClosedReconstructs V ξ C Q (γ-β) T w)
    (hr : Range β γ η) (s : ℝ) (hs : s ∈ Ioc 0 T) : w s = V.diagonal ξ C s := by
  funext y
  obtain ⟨A,_,ha⟩ := h s hs.1 hs.2 |y|
  have hy : y ∈ Icc (-|y|) |y| := ⟨neg_abs_le _,le_abs_self _⟩
  have he := ha s (left_mem_Icc.mpr hs.2) y hy s (left_mem_Icc.mpr hs.2) y hy
    (by simp [parabolicDist, radius, sqrt_nonneg])
  rw [Jet.evalForcing_eq] at he
  exact diagonal_unique hr he

theorem ClosedModelled.reconstructs_forcing (hv : ClosedModelled V Q β γ η T)
    (hr : Range β γ η) (hξ : ContinuousOn ξ.uncurry {z | z.1 ∈ Ioc 0 T})
    (hC : ContinuousOn C.uncurry {z | z.1 ∈ Ioc 0 T}) :
    ClosedReconstructs V ξ C Q (γ-β) T (V.diagonal ξ C) := by
  intro b hb _ R
  obtain ⟨B,hB,h⟩ := hv R
  have hi : {p : Point | p.1 ∈ Icc b T} ⊆ {p | p.1 ∈ Ioc 0 T} :=
    fun _ hz => ⟨hb.trans_le hz.1,hz.2⟩
  simpa only [Jet.evalForcing_eq, Jet.diagonal] using
    h.diagonal_bound hr hB hb (hξ.mono hi) (hC.mono hi)

/-- Arbitrary modelled forcing jets have the asserted rescaled test
estimate. No fixed point, time trace or smooth extension is used. -/
theorem Modelled.tested_forcing_local (hv : Modelled V Q β γ η T) (hr : Range β γ η)
    (hQ : ContinuousOn Q.uncurry {z | z.1 ∈ Ioo 0 T})
    (hξ : ContinuousOn ξ.uncurry {z | z.1 ∈ Ioo 0 T})
    (hC : ContinuousOn C.uncurry {z | z.1 ∈ Ioo 0 T}) :
    TestedReconstruction (V.diagonal ξ C) (V.evalForcing ξ C Q) (γ-β) T := by
  have hj {S : ℝ} (hS : S < T) : {p : Point | p.1 ∈ Ioc 0 S} ⊆ {p | p.1 ∈ Ioo 0 T} :=
    fun _ hz => ⟨hz.1,hz.2.trans_lt hS⟩
  refine TestedReconstruction.of_pointwise (sub_pos.mpr hr.regularity) ?_ ?_ ?_
  · rintro ⟨s,y⟩ hs
    change s ∈ Ioo 0 T at hs
    obtain ⟨S,hS,hT⟩ := exists_between hs.2
    have hc : ClosedModelled V Q β γ η S := hv S hT
    obtain ⟨hu,hh,_⟩ := hc.continuous hr (hQ.mono (hj hT))
    have hm : {z : Point | z.1 ∈ Ioc 0 S} ∈ 𝓝 (s,y) :=
      continuous_fst.continuousAt.preimage_mem_nhds (Ioc_mem_nhds hs.1 hS)
    have h := ((hξ.mono (hj hT)).smul hu).sub ((hC.mono (hj hT)).smul hh)
    exact (h.continuousAt hm).continuousWithinAt
  · intro s y
    have he : (V.evalForcing ξ C Q s y).uncurry = fun z : Point =>
        ξ z.1 z.2 • V.expand Q s y z.1 z.2 - C z.1 z.2 • V.h s y :=
      funext fun z => V.evalForcing_eq ξ C Q s y z.1 z.2
    rw [he]
    have hu : ContinuousOn (V.expand Q s y).uncurry {p | p.1 ∈ Ioo 0 T} :=
      (continuousOn_const.add ((hQ.sub continuousOn_const).smul continuousOn_const)).add
        ((continuous_snd.continuousOn.sub continuousOn_const).smul continuousOn_const)
    exact (hξ.smul hu).sub (hC.smul continuousOn_const)
  · intro b S hb hbS hS
    have hc : ClosedModelled V Q β γ η S := hv S hS
    exact hc.reconstructs_forcing hr (hξ.mono (hj hS)) (hC.mono (hj hS)) b hb hbS

theorem Modelled.tested_forcing (hr : Range β γ η) (hd : SmoothWindow d ξ C T)
    (hv : Modelled V d.Q β γ η T) :
    TestedReconstruction (V.diagonal ξ C) (V.evalForcing ξ C d.Q) (γ-β) T :=
  hv.tested_forcing_local hr hd.continuous.continuousOn
    (hd.driver.continuousOn.mono fun _ hz => hz.2)
    (hd.subtraction.continuousOn.mono fun _ hz => hz.2)

end GPAM.Six
