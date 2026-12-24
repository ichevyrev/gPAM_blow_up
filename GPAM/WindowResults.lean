module

public import GPAM.WindowFixed
public import GPAM.WindowBoundary
import all GPAM.WindowUnique

/-!
# Lemma 4.3 on an arbitrary closed time window

The model is used through its restrictions to the given window. Tests
in the interior determine the smooth representatives, including their
endpoint values by continuity. The weighted norms and integral equation
are written in elapsed time, with an explicit translation identity.
-/

@[expose] public section
noncomputable section

open Set Real Filter Topology
open scoped ContDiff
namespace GPAM.Six
open Negative

variable {β γ η t₀ S : ℝ} {d : Data} {ξ C ξ' C' : Field} {g : ℂ → ℂ}
  {a : ℝ → ℂ} {U V : Jet} {u : State}

/-- A smooth presentation on the closed interval. There is no condition
on the fields, the solution, or the realisations at earlier times. -/
structure ClosedPresentation (d : Data) (ξ C : Field) (t₀ S : ℝ) : Prop where
  driver : ContDiffOn ℝ ∞ ξ.uncurry {z | z.1 ∈ Icc t₀ S}
  subtraction : ContDiffOn ℝ ∞ C.uncurry {z | z.1 ∈ Icc t₀ S}
  potential : ContDiffOn ℝ ∞ d.Q.uncurry {z | z.1 ∈ Icc t₀ S}
  periodic : ∀ t ∈ Icc t₀ S, Function.Periodic (ξ t) (2*π) ∧ Function.Periodic (C t) (2*π) ∧
    Function.Periodic (d.Q t) (2*π)
  columns : ∀ z : Point, z.1 ∈ Ioo t₀ S → ∀ i, ∀ φ : PlaneTest,
    tsupport φ ⊆ {p | p.1 ∈ Ioo t₀ S} →
    realise d z (unit i) φ = ∫ t, ∫ x, columnValue ξ C d.Q z i t x * φ (t,x)

theorem ClosedPresentation.unique (hd : ClosedPresentation d ξ C t₀ S)
    (hd' : ClosedPresentation d ξ' C' t₀ S) (hS : t₀ < S) :
    ∀ t ∈ Icc t₀ S, ξ t = ξ' t ∧ C t = C' t := by
  let D := {p : Point | p.1 ∈ Ioo t₀ S}
  have ho : IsOpen D := isOpen_Ioo.preimage continuous_fst
  have hi : D ⊆ {p : Point | p.1 ∈ Icc t₀ S} := fun _ hz => Ioo_subset_Icc_self hz
  have he (t : ℝ) (ht : t ∈ Ioo t₀ S) (x : ℝ) (i : Basis)
      (φ : PlaneTest) (hφ : tsupport φ ⊆ D) :=
    (hd.columns (t,x) ht i φ hφ).symm.trans (hd'.columns (t,x) ht i φ hφ)
  have hc {ζ B : Field} (hw : ClosedPresentation d ζ B t₀ S) (z : Point) :
      ContinuousOn (columnValue ζ B d.Q z .product).uncurry D :=
    (((hw.potential.continuousOn.sub continuousOn_const).mul hw.driver.continuousOn).sub
      hw.subtraction.continuousOn).mono hi
  have extend {f g : Field} (hf : ContinuousOn f.uncurry {z | z.1 ∈ Icc t₀ S})
      (hg : ContinuousOn g.uncurry {z | z.1 ∈ Icc t₀ S})
      (h : ∀ t ∈ Ioo t₀ S, ∀ x, f t x = g t x) (t : ℝ) (ht : t ∈ Icc t₀ S) : f t = g t := by
    funext x
    have hx : Continuous (fun s : ℝ => (s,x)) := continuous_id.prodMk continuous_const
    have h' : EqOn (fun s => f s x) (fun s => g s x) (Ioo t₀ S) := fun s hs => h s hs x
    exact h'.of_subset_closure (t := Icc t₀ S) (hf.comp hx.continuousOn (fun _ hs => hs))
      (hg.comp hx.continuousOn (fun _ hs => hs)) Ioo_subset_Icc_self
      (by rw [closure_Ioo hS.ne]) ht
  intro t ht
  refine ⟨extend hd.driver.continuousOn hd'.driver.continuousOn ?_ t ht,
    extend hd.subtraction.continuousOn hd'.subtraction.continuousOn ?_ t ht⟩
  · intro s hs x
    exact eqOn_of_tests ho (hd.driver.continuousOn.mono hi) (hd'.driver.continuousOn.mono hi)
      (he s hs x .driver) (show (s,x) ∈ D from hs)
  intro s hs x
  have hp := eqOn_of_tests ho (hc hd (s,x)) (hc hd' (s,x)) (he s hs x .product)
    (show (s,x) ∈ D from hs)
  simpa [columnValue] using hp

/-- Elapsed time is zero at the physical time t₀. -/
def elapsed {E : Type} (t₀ : ℝ) (f : ℝ → E) : ℝ → E := fun t => f (t₀+t)

def Jet.elapsed (U : Jet) (t₀ : ℝ) : Jet :=
  ⟨Six.elapsed t₀ U.u, Six.elapsed t₀ U.h, Six.elapsed t₀ U.a⟩

private theorem to_window {t : ℝ} (ht : t ∈ Icc 0 (S-t₀)) : t₀+t ∈ Icc t₀ S :=
  ⟨by linarith [ht.1], by linarith [ht.2]⟩

private theorem smooth_elapsed {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → ℝ → E} (hf : ContDiffOn ℝ ∞ f.uncurry {p | p.1 ∈ Icc t₀ S}) :
    ContDiffOn ℝ ∞ (elapsed t₀ f).uncurry {p | p.1 ∈ Icc 0 (S-t₀)} :=
  hf.comp ((contDiffOn_const.add contDiffOn_fst).prodMk contDiffOn_snd)
    (fun _ hp => to_window hp)

theorem duhamel_elapsed (t₀ : ℝ) (a : ℝ → ℂ) (w : State) (t x : ℝ) :
    duhamel a (elapsed t₀ w) (t-t₀) x =
      heatAverage (t-t₀) a x + ∫ s in t₀..t, heatAverage (t-s) (w s) x := by
  rw [duhamel]
  congr 1
  simpa only [add_zero,add_sub_cancel,← sub_sub,elapsed] using
    (intervalIntegral.integral_comp_add_left (a := 0) (b := t-t₀)
      (fun s => heatAverage (t-s) (w s) x) t₀)

/-- Fixed point for the given model. The local smooth presentation is
existential and is determined by the model on the closed window. -/
def SolvesOn (d : Data) (g : ℂ → ℂ) (a : ℝ → ℂ) (β γ η t₀ S : ℝ) (U : Jet) : Prop :=
  ∃ ξ C, ClosedPresentation d ξ C t₀ S ∧
    ClosedFixedPoint (elapsed t₀ d.Q) (elapsed t₀ ξ) (elapsed t₀ C) g a β γ η (S-t₀)
      (U.elapsed t₀)

theorem SolvesOn.periodic (h : SolvesOn d g a β γ η t₀ S U) :
    (∀ t ∈ Icc t₀ S, Function.Periodic (U.u t) (2*π)) ∧
    ∀ t ∈ Ioc t₀ S, Function.Periodic (U.h t) (2*π) ∧ Function.Periodic (U.a t) (2*π) := by
  obtain ⟨_,_,hd,h⟩ := h
  have hp := h.periodic_higher (fun _ ht => (hd.periodic _ (to_window ht)).2.2)
  constructor
  · intro t ht
    simpa [Jet.elapsed,elapsed] using
      h.periodic (t-t₀) ⟨by linarith [ht.1],by linarith [ht.2]⟩
  intro t ht
  simpa [Jet.elapsed,elapsed] using
    hp (t-t₀) ⟨by linarith [ht.1],by linarith [ht.2]⟩

private theorem ClosedPresentation.lift (hd : ClosedPresentation d ξ C t₀ S)
    (hS : t₀ < S) (hr : Range β γ η) (hg : ContDiff ℝ ∞ g)
    (hu : ContDiffOn ℝ ∞ u.uncurry {z | z.1 ∈ Icc t₀ S})
    (hp : ∀ t ∈ Icc t₀ S, Function.Periodic (u t) (2*π))
    (he : ∀ t ∈ Ioo t₀ S, ∀ x, heat u t x = reaction ξ C g u t x) :
    ClosedFixedPoint (elapsed t₀ d.Q) (elapsed t₀ ξ) (elapsed t₀ C) g (u t₀) β γ η
      (S-t₀) ((Six.lift d.Q g u).elapsed t₀) := by
  have ha : u t₀ = elapsed t₀ u 0 := by simp [elapsed]
  rw [ha]
  refine closed_lift (sub_pos.mpr hS) hr hg (smooth_elapsed hd.potential)
    (smooth_elapsed hd.driver).continuousOn (smooth_elapsed hd.subtraction).continuousOn
    (fun _ ht => (hd.periodic _ (to_window ht)).1)
    (fun _ ht => (hd.periodic _ (to_window ht)).2.1)
    (smooth_elapsed hu) (fun _ ht => hp _ (to_window ht)) ?_
  intro t ht x
  have ht' : t₀+t ∈ Ioo t₀ S := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  simpa only [heat, elapsed,reaction,deriv_comp_const_add (fun r => u r x) t₀ t] using
    he (t₀+t) ht' x

/-- Lemma 4.3. All assumptions concern the given closed cylinder and
the PDE need only hold at interior times. Agreement includes the
terminal values of all three coefficients, and only the value at the
initial time. -/
theorem unique_smooth_lift_on (hd : ClosedPresentation d ξ C t₀ S)
    (hS : t₀ < S) (hr : Range β γ η) (hg : ContDiff ℝ ∞ g)
    (hu : ContDiffOn ℝ ∞ u.uncurry {z | z.1 ∈ Icc t₀ S})
    (hp : ∀ t ∈ Icc t₀ S, Function.Periodic (u t) (2*π))
    (he : ∀ t ∈ Ioo t₀ S, ∀ x, heat u t x = reaction ξ C g u t x) :
    SolvesOn d g (u t₀) β γ η t₀ S (lift d.Q g u) ∧
      ∀ V, SolvesOn d g (u t₀) β γ η t₀ S V → ClosedAgree V (lift d.Q g u) t₀ S := by
  refine ⟨⟨ξ,C,hd,hd.lift hS hr hg hu hp he⟩, ?_⟩
  rintro V ⟨ζ,B,hd',hv⟩
  have he' (t : ℝ) (ht : t ∈ Ioo t₀ S) (x : ℝ) : heat u t x = reaction ζ B g u t x := by
    obtain ⟨h₁,h₂⟩ := hd.unique hd' hS t (Ioo_subset_Icc_self ht)
    rw [he t ht x, reaction, reaction, h₁, h₂]
  have hq := (smooth_elapsed hd'.potential).continuousOn
  have hm := (hd'.lift hS hr hg hu hp he').mild hr hq
  have ha := hv.unique_of_mild (sub_pos.mpr hS) hr hg hq
    (smooth_elapsed hd'.driver).continuousOn (smooth_elapsed hd'.subtraction).continuousOn
    (fun _ ht => (hd'.periodic _ (to_window ht)).1)
    (fun _ ht => (hd'.periodic _ (to_window ht)).2.1) (smooth_elapsed hu).continuousOn hm
  constructor
  · intro t ht
    simpa only [Jet.elapsed,elapsed,lift,add_sub_cancel] using
      ha.1 (t-t₀) ⟨by linarith [ht.1],by linarith [ht.2]⟩
  intro t ht
  simpa only [Jet.elapsed,elapsed,lift,add_sub_cancel] using
    ha.2 (t-t₀) ⟨by linarith [ht.1],by linarith [ht.2]⟩

/-- Restricting the half-open formulation used for the counterexample
gives the closed fixed point with the same jet, including its values at S. -/
theorem Solution.solvesOn {T : ℝ} (h : Solution d ξ C g a β γ η T U) (hS : S < T)
    (hpξ : ∀ t ∈ Icc 0 S, Function.Periodic (ξ t) (2*π))
    (hpC : ∀ t ∈ Icc 0 S, Function.Periodic (C t) (2*π))
    (hpQ : ∀ t ∈ Icc 0 S, Function.Periodic (d.Q t) (2*π)) :
    SolvesOn d g a β γ η 0 S U := by
  have hi : {p : Point | p.1 ∈ Icc 0 S} ⊆ {p | p.1 < T} := fun _ hz => hz.2.trans_lt hS
  have hj : Icc 0 S ⊆ Ico 0 T := fun _ hz => ⟨hz.1,hz.2.trans_lt hS⟩
  have hk : Ioc 0 S ⊆ Ioo 0 T := fun _ hz => ⟨hz.1,hz.2.trans_lt hS⟩
  refine ⟨ξ,C,⟨h.window.driver.mono hi,h.window.subtraction.mono hi,h.window.potential.mono hi,
    fun t ht => ⟨hpξ t ht,hpC t ht,hpQ t ht⟩,
    fun z hz i φ hφ => h.window.columns z (hz.2.trans hS) i φ
      (fun p hp => (show p.1 < S from (hφ hp).2).trans hS)⟩,?_⟩
  have hs (f : State) : elapsed 0 f = f := by funext t; simp [elapsed]
  have he : U.elapsed 0 = U := by simp [Jet.elapsed,hs]
  rw [he,sub_zero]
  have hel (f : Field) : elapsed 0 f = f := by funext t; simp [elapsed]
  rw [hel,hel,hel]
  obtain ⟨w,hw,heq⟩ := h.equation
  exact ⟨h.modelled S hS,h.forcing S hS,fun x => (h.trace x).mono (fun _ hz => hj hz),
    fun t ht => h.periodic t (hj ht), w, fun b hb hbS => hw b S hb hbS hS,
    fun t ht => heq.value t (hj ht), fun t ht => heq.noise t (hk ht),
    fun t ht => heq.space t (hk ht)⟩

/-- The physical-time heat convolution of Section 4.2. -/
def heatFrom (t₀ : ℝ) (a : ℝ → ℂ) (w : State) : State :=
  fun t x => heatAverage (t-t₀) a x + ∫ s in t₀..t, heatAverage (t-s) (w s) x

/-- The three projected equations in physical time. The reconstructed
source at positive elapsed times is independent of the presentation. -/
theorem SolvesOn.coordinates (h : SolvesOn d g a β γ η t₀ S U)
    (hd : ClosedPresentation d ξ C t₀ S) (hS : t₀ < S) (hr : Range β γ η) :
    let w := (force g U).diagonal ξ C
    let H := heatFrom t₀ a w
    (∀ t ∈ Icc t₀ S, U.u t = H t) ∧
    ∀ t ∈ Ioc t₀ S, w t = reaction ξ C g U.u t ∧
      U.h t = (force g U).u t ∧ ∀ x, U.a t x = deriv (H t) x - deriv (d.Q t) x • g (U.u t x) := by
  obtain ⟨ζ,B,hd',hf⟩ := h
  obtain ⟨v,hv,hval,hn,hx⟩ := hf.equation
  let w := (force g U).diagonal ξ C
  have hw (s : ℝ) (hs : s ∈ Ioc 0 (S-t₀)) : v s = elapsed t₀ w s := by
    obtain ⟨h₁,h₂⟩ := hd'.unique hd hS _ (to_window (Ioc_subset_Icc_self hs))
    rw [hv.unique hr _ hs]
    funext y
    simp only [w,Jet.diagonal,force,Jet.elapsed,elapsed,h₁,h₂]
  have he (t : ℝ) (ht : t ∈ Icc t₀ S) :
      duhamel a v (t-t₀) = heatFrom t₀ a w t := by
    funext y
    rw [heatFrom, ← duhamel_elapsed, duhamel, duhamel]
    congr 1
    apply intervalIntegral.integral_congr_ae
    refine Eventually.of_forall fun s hs => ?_
    rw [uIoc_of_le (sub_nonneg.mpr ht.1)] at hs
    rw [hw s ⟨hs.1,hs.2.trans (sub_le_sub_right ht.2 t₀)⟩]
  constructor
  · intro t ht
    have hu := hval (t-t₀) ⟨by linarith [ht.1],by linarith [ht.2]⟩
    rw [he t ht] at hu
    simpa only [Jet.elapsed,elapsed,add_sub_cancel] using hu
  intro t ht
  have ht' : t-t₀ ∈ Ioc 0 (S-t₀) := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hh : U.h t = (force g U).u t := by
    simpa only [Jet.elapsed,elapsed,force,add_sub_cancel] using hn _ ht'
  refine ⟨?_,hh,?_⟩
  · funext y
    simp only [Jet.diagonal, reaction, force, hh]
  intro x
  have ha := hx _ ht' x
  rw [he t (Ioc_subset_Icc_self ht)] at ha
  simpa only [Jet.elapsed,elapsed,force,add_sub_cancel,w] using ha

end GPAM.Six
