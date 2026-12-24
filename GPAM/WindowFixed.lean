module

public import GPAM.WindowTests
public import GPAM.WindowDuhamel

/-!
# The projected equation with a closed terminal time

Here the time argument denotes elapsed time. The extension from an
arbitrary initial time is in WindowResults. Uniqueness first follows
for the leading coefficient in the half-open interval. Its terminal
value is then fixed by the weighted estimates, and the projected
equation determines both higher coefficients there.
-/

@[expose] public section
noncomputable section

open Set Real Filter Topology
open scoped ContDiff
namespace GPAM.Six
open Negative

variable {β γ η T : ℝ} {Q ξ C : Field} {g : ℂ → ℂ} {a : ℝ → ℂ}
  {U V : Jet} {u : State}

/-- The fixed point equations on a closed window in elapsed time.
The spatial and noise coefficients have no prescribed initial trace. -/
structure ClosedFixedPoint (Q ξ C : Field) (g : ℂ → ℂ) (a : ℝ → ℂ)
    (β γ η T : ℝ) (U : Jet) : Prop where
  modelled : ClosedModelled U Q β γ η T
  forcing : ClosedModelled (force g U) Q β γ η T
  trace : ∀ x, ContinuousWithinAt U.u.uncurry {p | p.1 ∈ Icc 0 T} (0,x)
  periodic : ∀ t ∈ Icc 0 T, Function.Periodic (U.u t) (2*π)
  equation : ∃ w, ClosedReconstructs (force g U) ξ C Q (γ-β) T w ∧
    (∀ t ∈ Icc 0 T, U.u t = duhamel a w t) ∧
    (∀ t ∈ Ioc 0 T, U.h t = (force g U).u t) ∧
    (∀ t ∈ Ioc 0 T, ∀ x,
      U.a t x = deriv (duhamel a w t) x - deriv (Q t) x • (force g U).u t x)

def ClosedAgree (U V : Jet) (t₀ S : ℝ) : Prop :=
  (∀ t ∈ Icc t₀ S, U.u t = V.u t) ∧
  ∀ t ∈ Ioc t₀ S, U.h t = V.h t ∧ U.a t = V.a t

theorem ClosedFixedPoint.continuous (h : ClosedFixedPoint Q ξ C g a β γ η T U)
    (hr : Range β γ η) (hq : ContinuousOn Q.uncurry {z | z.1 ∈ Icc 0 T}) :
    ContinuousOn U.u.uncurry {z | z.1 ∈ Icc 0 T} := by
  rintro ⟨t,x⟩ ht
  change t ∈ Icc 0 T at ht
  rcases ht.1.eq_or_lt with rfl | ht'
  · exact h.trace x
  have hc := (h.modelled.continuous hr (hq.mono (fun _ hz => Ioc_subset_Icc_self hz))).1
  refine (hc (t,x) ⟨ht',ht.2⟩).mono_of_mem_nhdsWithin ?_
  have hpos : ∀ᶠ p : Point in 𝓝 (t,x), 0 < p.1 :=
    continuous_fst.continuousAt.eventually (lt_mem_nhds ht')
  filter_upwards [self_mem_nhdsWithin, hpos.filter_mono nhdsWithin_le_nhds] with p hp hp'
  exact ⟨hp',hp.2⟩

/-- The diagonal of the reconstructed forcing is the smooth reaction
at every positive elapsed time. -/
theorem ClosedFixedPoint.reaction_eq (h : ClosedFixedPoint Q ξ C g a β γ η T U)
    (t : ℝ) (ht : t ∈ Ioc 0 T) :
    (force g U).diagonal ξ C t = reaction ξ C g U.u t := by
  obtain ⟨_,_,_,hn,_⟩ := h.equation
  funext x
  simp only [Jet.diagonal, force, reaction, hn t ht]

theorem ClosedFixedPoint.mild (h : ClosedFixedPoint Q ξ C g a β γ η T U)
    (hr : Range β γ η) (hq : ContinuousOn Q.uncurry {z | z.1 ∈ Icc 0 T}) :
    Mild U.u T a (reaction ξ C g U.u) := by
  obtain ⟨w,hw,he,_⟩ := h.equation
  have hm : Mild U.u T a w :=
    ⟨(h.continuous hr hq).mono (fun _ hz => Ico_subset_Icc_self hz),
      fun t ht => h.periodic t (Ico_subset_Icc_self ht),
      fun t ht x => congrFun (he t (Ico_subset_Icc_self ht)) x⟩
  apply hm.restrict_source le_rfl
  intro t ht
  exact (hw.unique hr t (Ioo_subset_Ioc_self ht)).trans
    (h.reaction_eq t (Ioo_subset_Ioc_self ht))

theorem ClosedFixedPoint.agree_lift (h : ClosedFixedPoint Q ξ C g a β γ η T U)
    (hu : ∀ t ∈ Icc 0 T, U.u t = u t) : ClosedAgree U (lift Q g u) 0 T := by
  obtain ⟨_,_,he,hn,hs⟩ := h.equation
  refine ⟨hu, ?_⟩
  intro t ht
  have ht' := Ioc_subset_Icc_self ht
  constructor
  · rw [hn t ht]
    simp only [force, lift, hu t ht']
  · funext x
    rw [hs t ht x, ← he t ht']
    simp only [force, lift, hu t ht']

theorem ClosedFixedPoint.periodic_higher (h : ClosedFixedPoint Q ξ C g a β γ η T U)
    (hp : ∀ t ∈ Icc 0 T, Function.Periodic (Q t) (2*π)) :
    ∀ t ∈ Ioc 0 T, Function.Periodic (U.h t) (2*π) ∧ Function.Periodic (U.a t) (2*π) := by
  have he := h.agree_lift (u := U.u) (fun _ _ => rfl)
  intro t ht
  have hu := h.periodic t (Ioc_subset_Icc_self ht)
  have hq := hp t (Ioc_subset_Icc_self ht)
  rw [(he.2 t ht).1,(he.2 t ht).2]
  constructor <;> intro x <;> simp only [lift,hu x,deriv_periodic hu x,periodic_real_deriv hq x]

/-- At the final time no additional mild uniqueness result is needed.
The value agrees on a dense subset of the closed window. -/
theorem ClosedFixedPoint.unique_of_mild (h : ClosedFixedPoint Q ξ C g a β γ η T U)
    (hT : 0 < T) (hr : Range β γ η) (hg : ContDiff ℝ ∞ g)
    (hq : ContinuousOn Q.uncurry {z | z.1 ∈ Icc 0 T})
    (hξ : ContinuousOn ξ.uncurry {z | z.1 ∈ Icc 0 T})
    (hC : ContinuousOn C.uncurry {z | z.1 ∈ Icc 0 T})
    (hpξ : ∀ t ∈ Icc 0 T, Function.Periodic (ξ t) (2*π))
    (hpC : ∀ t ∈ Icc 0 T, Function.Periodic (C t) (2*π))
    (hu : ContinuousOn u.uncurry {z | z.1 ∈ Icc 0 T})
    (hm : Mild u T a (reaction ξ C g u)) : ClosedAgree U (lift Q g u) 0 T := by
  have hi : {z : Point | z.1 ∈ Ico 0 T} ⊆ {z | z.1 ∈ Icc 0 T} :=
    fun _ hz => Ico_subset_Icc_self hz
  have he := (h.mild hr hq).unique hm (hξ.mono hi) (hC.mono hi)
    (fun t ht => hpξ t (Ico_subset_Icc_self ht)) (fun t ht => hpC t (Ico_subset_Icc_self ht))
    (hg.of_le (by simp))
  apply h.agree_lift
  intro t ht
  funext x
  have hx : Continuous (fun s : ℝ => (s,x)) := continuous_id.prodMk continuous_const
  have he' : EqOn (fun s => U.u s x) (fun s => u s x) (Ico 0 T) :=
    fun s hs => congrFun (he s hs) x
  exact he'.of_subset_closure (t := Icc 0 T) ((h.continuous hr hq).comp hx.continuousOn (fun _ hs => hs))
    (hu.comp hx.continuousOn (fun _ hs => hs)) Ico_subset_Icc_self
    (by rw [closure_Ico hT.ne]) ht

theorem ClosedModelled.forcing_smooth (h : ClosedModelled U Q β γ η T)
    (hr : Range β γ η) (hq : ContDiffOn ℝ ∞ Q.uncurry {z | z.1 ∈ Icc 0 T})
    (hg : ContDiff ℝ ∞ g) : ClosedModelled (force g U) Q β γ η T := by
  refine h.forcing hr ?_ hg
  intro R
  obtain ⟨B,hB,hinc⟩ := closed_parabolic_lip (R := R) hq
  refine ⟨B,hB.le,fun t ht x hx s hs y hy hd => ?_⟩
  have hh := hinc t (Ioc_subset_Icc_self ht) x hx s (Ioc_subset_Icc_self hs) y hy hd
  rw [norm_eq_abs] at hh
  refine hh.trans (mul_le_mul_of_nonneg_left ?_ hB.le)
  simpa only [Real.rpow_one] using
    rpow_le_rpow_of_exponent_ge' (parabolicDist_nonneg ..) hd
      (by linarith [hr.upper] : 0 ≤ 2-β) (by linarith [hr.lower] : 2-β ≤ 1)

/-- The smooth lift is a fixed point even at the last time, with
no hypotheses to the left of the initial time. -/
theorem closed_lift (hT : 0 < T) (hr : Range β γ η) (hg : ContDiff ℝ ∞ g)
    (hq : ContDiffOn ℝ ∞ Q.uncurry {z | z.1 ∈ Icc 0 T})
    (hξ : ContinuousOn ξ.uncurry {z | z.1 ∈ Icc 0 T})
    (hC : ContinuousOn C.uncurry {z | z.1 ∈ Icc 0 T})
    (hpξ : ∀ t ∈ Icc 0 T, Function.Periodic (ξ t) (2*π))
    (hpC : ∀ t ∈ Icc 0 T, Function.Periodic (C t) (2*π))
    (hu : ContDiffOn ℝ ∞ u.uncurry {z | z.1 ∈ Icc 0 T})
    (hp : ∀ t ∈ Icc 0 T, Function.Periodic (u t) (2*π))
    (he : ∀ t ∈ Ioo 0 T, ∀ x, heat u t x = reaction ξ C g u t x) :
    ClosedFixedPoint Q ξ C g (u 0) β γ η T (lift Q g u) := by
  have hs : ClosedModelled (lift Q g u) Q β γ η T := by
    have hu' := closed_space hT hu
    have hq' := closed_space hT hq
    have hn := hg.comp_contDiffOn hu
    exact closed_modelled_of_slope hr hu hn (hu'.sub (hq'.smul hn)) hq hu' hq'
      (fun _ _ _ => rfl)
  have hf := hs.forcing_smooth hr hq hg
  have hg' : Continuous (fderiv ℝ g) := (hg.fderiv_right (m := ∞) (by simp)).continuous
  have hv := hg.continuous.comp_continuousOn hu.continuousOn
  have hc : ContinuousOn (reaction ξ C g u).uncurry {z | z.1 ∈ Icc 0 T} :=
    (hξ.smul hv).sub (hC.smul ((hg'.comp_continuousOn hu.continuousOn).clm_apply hv))
  have hper (s : ℝ) (hs : s ∈ Icc 0 T) : Function.Periodic (reaction ξ C g u s) (2*π) := by
    intro x
    simp only [reaction, hpξ s hs x, hpC s hs x, hp s hs x]
  have hd := closed_duhamel hT hu hp hc hper he
  have hi : {z : Point | z.1 ∈ Ioc 0 T} ⊆ {z | z.1 ∈ Icc 0 T} :=
    fun _ hz => Ioc_subset_Icc_self hz
  refine ⟨hs,hf,fun x => hu.continuousOn (x := (0,x)) ⟨le_rfl,hT.le⟩,hp,
    reaction ξ C g u,hf.reconstructs_forcing hr (hξ.mono hi) (hC.mono hi),hd,
    fun _ _ => rfl,?_⟩
  intro t ht x
  rw [← hd t (Ioc_subset_Icc_self ht)]
  rfl

end GPAM.Six
