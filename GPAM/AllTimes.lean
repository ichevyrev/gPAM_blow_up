module

public import GPAM.GlobalEquation
public import GPAM.WindowResults
public import GPAM.NestedColumn
public import GPAM.CorrectionPartials
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# The two approximating families

The variable-counterterm truncations stabilise in the smooth past.
The canonical sequence belongs to the one-parameter renormalisation orbit
at each cutoff. The same coefficient and initial datum occur throughout.
-/

@[expose] public section
noncomputable section

open Set Real Filter Topology
open scoped ContDiff
namespace GPAM.Six
open Negative

/-- Conclusions for the truncations of Proposition 4.1. The source fields,
solutions and convergence statements here concern one common sequence. -/
structure Stabilising (K : Field) (d : Data) (g : ℂ → ℂ) (a : ℝ → ℂ) (u : State)
    (T : ℝ) (Ξ C : ℕ → Field) (v : ℕ → State) : Prop where
  smooth : ∀ n, BandKernel (Ξ n) ∧ BandKernel (C n)
  global : ∀ n, GlobalEquation (Ξ n) (C n) g a (v n)
  convergence : ∀ β : ℝ, 1 < β → β < 4/3 →
    StripConvergence (fun n => pairModel K (Ξ n) (C n)) d β
  stability : ∀ S < T, ∀ᶠ n in atTop,
    AgreeThrough (pairModel K (Ξ n) (C n)) d S ∧ ∀ t ∈ Icc 0 S, v n t = u t

variable {F f c : ℝ → ℝ} {K : Field} {T : ℝ} {g : ℂ → ℂ}

theorem stabilising (h : ClassicalBlowup F f c T g) (hK : Remainder K) :
    ∃ v, Stabilising K (adjustedLimit F f c K T) g (profile f T 0) (profile f T)
      T (fun n => truncNoise f n T) (fun n => truncCounterterm c n T) v := by
  obtain ⟨v,hv,hs⟩ := h.global_truncations
  have he (n : ℕ) := truncation_pair h.data hK T n
  refine ⟨v,fun n => (smooth_model_global h.data hK T n).compact_fields,hv,?_,?_⟩
  · intro β hb hb'
    simp_rw [he]
    exact truncation_strips h.data hK T hb hb'
  intro S hS
  filter_upwards [truncations_agree h.data hK hS,hs S hS] with n hn hv'
  rw [he]
  exact ⟨hn,hv'⟩

/-- The extra conclusions of Section 4 for the same trajectory, model,
and forcing representatives as in the main result. -/
structure LiftedExplosion (d : Data) (ξ C : Field) (g : ℂ → ℂ) (a : ℝ → ℂ)
    (u : State) (U : Jet) (T β γ η : ℝ) : Prop where
  cutoffs : Cutoffs β γ
  maximal : MaximalAt d g a β γ η T U
  solution : Solution d ξ C g a β γ η T U
  restrict : ∀ S < T, SolvesOn d g a β γ η 0 S U
  periodic : ∀ t ∈ Ioo 0 T, Function.Periodic (U.h t) (2*π) ∧ Function.Periodic (U.a t) (2*π)
  reconstruction : ReconstructsSolution U d.Q γ T u
  tested : TestedReconstruction u (U.expand d.Q) γ T
  forcing : TestedReconstruction ((force g U).diagonal ξ C)
    ((force g U).evalForcing ξ C d.Q) (γ-β) T
  smooth : ContDiffOn ℝ ∞ u.uncurry {z | z.1 < T}
  closed_unique : ∀ S ∈ Ioo 0 T, ∀ V, SolvesOn d g a β γ η 0 S V → ClosedAgree V U 0 S
  diverges : ∀ M : ℝ, ∀ᶠ S in 𝓝[<] T, ∀ V, SolvesOn d g a β γ η 0 S V →
    ∀ B, OnCylinder V d.Q β γ η S 1 B → M < B
  no_closed_extension : ∀ L > T, ¬ ∃ V, Modelled V d.Q β γ η L ∧
    ∀ S ∈ Ioo 0 T, SolvesOn d g a β γ η 0 S V
  force_periodic : ∀ t ∈ Ioo 0 T, Function.Periodic ((force g U).u t) (2*π) ∧
    Function.Periodic ((force g U).h t) (2*π) ∧ Function.Periodic ((force g U).a t) (2*π)
  projection : ∀ X P : Field, (∀ t ∈ Ioo 0 T, Differentiable ℝ (X t) ∧ Differentiable ℝ (P t)) →
    Integration.TaylorProjection U (force g U) ⟨d.Q,X,P⟩
      (duhamel a ((force g U).diagonal ξ C)) T

theorem lifted_explosion (h : ClassicalBlowup F f c T g) (hK : Remainder K)
    {β γ η : ℝ} (hr : Range β γ η) :
    let d := adjustedLimit F f c K T
    let u := profile f T
    LiftedExplosion d (noise f T) (counterterm c T) g (u 0) u (lift d.Q g u) T β γ η := by
  have hw := smooth_window_global h.data hK T
  have hp := periodic_global h.data hK T
  have hm := maximal_lift h hr hw
  have hs := lift_solution hr hw h.smooth h.smooth_profile h.mild
  let d := adjustedLimit F f c K T
  let u := profile f T
  let U := lift d.Q g u
  have hc (S : ℝ) (hS : S ∈ Ioo 0 T) (V : Jet) (hv : SolvesOn d g (u 0) β γ η 0 S V) :
      ClosedAgree V U 0 S := by
    have hi : {p : Point | p.1 ∈ Icc 0 S} ⊆ {p | p.1 < T} := fun _ hz => hz.2.trans_lt hS.2
    have hd : ClosedPresentation d (noise f T) (counterterm c T) 0 S :=
      ⟨hw.driver.mono hi,hw.subtraction.mono hi,hw.potential.mono hi,
        fun t _ => ⟨h.periodic_noise t,counterterm_periodic c T t,hp.potential t⟩,
        fun z hz i φ hφ => hw.columns z (hz.2.trans hS.2) i φ
          (fun p hy => (show p.1 < S from (hφ hy).2).trans hS.2)⟩
    exact (unique_smooth_lift_on hd hS.1 hr h.smooth (h.smooth_profile.mono hi)
      (fun t _ => h.periodic t) (fun t ht => h.renormalised t ⟨ht.1.le,ht.2.trans hS.2⟩)).2 V hv
  have hdiv (M : ℝ) : ∀ᶠ S in 𝓝[<] T, ∀ V, SolvesOn d g (u 0) β γ η 0 S V →
      ∀ B, OnCylinder V d.Q β γ η S 1 B → M < B := by
    filter_upwards [Ioo_mem_nhdsLT h.time_pos,h.explosion M] with S hS he
    intro V hv B hB
    have hh := (hB.size S ⟨hS.1,le_rfl⟩ 0 (by constructor <;> norm_num)).1
    rw [(hc S hS V hv).1 S ⟨hS.1.le,le_rfl⟩] at hh
    exact (he 0).trans_le hh
  refine ⟨hr.cutoffs,hm,hs,fun S hS => hs.solvesOn hS (fun t _ => h.periodic_noise t)
    (fun t _ => counterterm_periodic c T t) (fun t _ => hp.potential t),
    Solves.periodic hp hm.solution,hs.modelled.reconstructs hr,
    (hs.tested hr h.smooth).1,(hs.tested hr h.smooth).2,h.smooth_profile,hc,hdiv,?_,?_,?_⟩
  · rintro L hL ⟨V,hV,hv⟩
    obtain ⟨B,_,hb⟩ := hV T hL 1
    obtain ⟨t,ht,hex⟩ := ((show ∀ᶠ t in 𝓝[<] T, t ∈ Ioo 0 T from
      Ioo_mem_nhdsLT h.time_pos).and (h.explosion B)).exists
    have he := (hb.size t ⟨ht.1,ht.2.le⟩ 0 (by constructor <;> norm_num)).1
    rw [(hc t ht V (hv t ht)).1 t ⟨ht.1.le,le_rfl⟩] at he
    exact (hex 0).not_ge he
  · intro t ht
    obtain ⟨hh,ha⟩ := Solves.periodic hp hm.solution t ht
    have hu := hs.periodic t (Ioo_subset_Ico_self ht)
    exact ⟨fun x => congrArg g (hu x),fun x => by simp only [force,hu x,hh x],
      fun x => by simp only [force,hu x,ha x]⟩
  intro X P hXP
  let w := (force g U).diagonal (noise f T) (counterterm c T)
  have he (t : ℝ) (ht : t ∈ Ico 0 T) : u t = duhamel (u 0) w t := funext (h.mild.duhamel t ht)
  apply (Integration.projected_iff U (force g U) ⟨d.Q,X,P⟩ (u 0) w T ?_).mpr
  · refine ⟨he,fun _ _ => rfl,fun t ht x => ?_⟩
    rw [← he t (Ioo_subset_Ico_self ht)]
    rfl
  intro t ht x
  rw [← he t (Ioo_subset_Ico_self ht)]
  have ho : IsOpen {p : Point | p.1 < T} := isOpen_lt continuous_fst continuous_const
  have hq := (hw.potential.contDiffAt (ho.mem_nhds (x := (t,x)) ht.2)).differentiableAt (by simp)
  have hd := hq.hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_const x t).prodMk (hasDerivAt_id' x))
  exact ⟨(profile_smooth_space h.data ht.2).differentiable (by simp) x,hd.differentiableAt,
    (hXP t ht).1 x,(hXP t ht).2 x⟩

end GPAM.Six
