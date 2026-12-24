module

public import GPAM.SmoothWindow
public import GPAM.JetBounds
public import GPAM.JetDiagonal
public import GPAM.MildBlowup
import Mathlib.Tactic.Module

/-!
# The projected heat equation on a smooth window

The forcing reconstruction is specified by a local error estimate against
the three realised columns. Its value, the reduced reaction and continuity
of the solution are conclusions. The equation uses the actual Gaussian
semigroup and the degree-one Taylor polynomial after subtracting IΞ.
-/

@[expose] public section
noncomputable section

open Set Real
open scoped ContDiff
namespace GPAM.Six
open Negative

variable {β γ η T S : ℝ} {d : Data} {ξ C Q : Field} {U V : Jet} {g : ℂ → ℂ}
  {a : ℝ → ℂ} {u w : State}

theorem Jet.expand_columns (U : Jet) (d : Data) (s y t x : ℝ) :
    U.expand d.Q s y t x =
      evaluate d (s,y) (unit .driver) (t,x) • U.u s y +
      evaluate d (s,y) (unit .product) (t,x) • U.h s y +
      evaluate d (s,y) (unit .space) (t,x) • U.a s y := by
  obtain ⟨h₁,h₂,h₃⟩ := evaluate_columns d (s,y) (t,x)
  rw [h₁,h₂,h₃,one_smul]
  rfl

def Jet.evalForcing (V : Jet) (ξ C Q : Field) (s y t x : ℝ) : ℂ :=
  columnValue ξ C Q (s,y) .driver t x • V.u s y +
  columnValue ξ C Q (s,y) .product t x • V.h s y +
  columnValue ξ C Q (s,y) .space t x • V.a s y

theorem Jet.evalForcing_eq (V : Jet) (ξ C Q : Field) (s y t x : ℝ) :
    V.evalForcing ξ C Q s y t x = ξ t x • V.expand Q s y t x - C t x • V.h s y := by
  simp only [evalForcing, columnValue, coordinate, expand]
  module

/-- On a smooth model we can use the stronger pointwise version of the
positive-order local reconstruction estimate. This only tests positive
times. The time integral below starts at zero. -/
def Reconstructs (V : Jet) (ξ C Q : Field) (δ T : ℝ) (w : State) : Prop :=
  ∀ b S : ℝ, 0 < b → b ≤ S → S < T → ∀ R : ℝ, ∃ A : ℝ, 0 < A ∧
    ∀ t ∈ Icc b S, ∀ x ∈ Icc (-R) R, ∀ s ∈ Icc b S, ∀ y ∈ Icc (-R) R,
      parabolicDist t x s y ≤ min (radius t) (radius s) →
      ‖w t x - V.evalForcing ξ C Q s y t x‖ ≤ A * parabolicDist t x s y ^ δ

def Jet.diagonal (V : Jet) (ξ C : Field) : State :=
  fun t x => ξ t x • V.u t x - C t x • V.h t x

theorem reconstruct (hr : Range β γ η) (hd : SmoothWindow d ξ C T)
    (hv : Modelled V d.Q β γ η T) :
    Reconstructs V ξ C d.Q (γ-β) T (V.diagonal ξ C) := by
  intro b S hb hbS hS R
  simpa only [Jet.evalForcing_eq, Jet.diagonal] using
    hv.diagonal_bound hr hd.driver.continuousOn hd.subtraction.continuousOn hb hbS hS R

theorem Reconstructs.unique (h : Reconstructs V ξ C Q (γ-β) T w)
    (hr : Range β γ η) (s : ℝ) (hs : s ∈ Ioo 0 T) : w s = V.diagonal ξ C s := by
  funext y
  obtain ⟨A,_,ha⟩ := h s s hs.1 le_rfl hs.2 |y|
  have hy : y ∈ Icc (-|y|) |y| := ⟨neg_abs_le _,le_abs_self _⟩
  have he := ha s (left_mem_Icc.mpr le_rfl) y hy s (left_mem_Icc.mpr le_rfl) y hy
    (by simp [parabolicDist, radius, sqrt_nonneg])
  rw [Jet.evalForcing_eq] at he
  exact diagonal_unique hr he

/-- Full heat convolution, including the initial datum. -/
def duhamel (a : ℝ → ℂ) (w : State) : State :=
  fun t x => heatAverage t a x + ∫ s in (0:ℝ)..t, heatAverage (t-s) (w s) x

/-- The nonpolynomial output is the coefficient of Ξ in the forcing.
The polynomial output is computed from the full convolution. -/
structure Projected (U V : Jet) (Q : Field) (a : ℝ → ℂ) (w : State) (T : ℝ) : Prop where
  value : ∀ t ∈ Ico 0 T, U.u t = duhamel a w t
  noise : ∀ t ∈ Ioo 0 T, U.h t = V.u t
  space : ∀ t ∈ Ioo 0 T, ∀ x,
    U.a t x = deriv (duhamel a w t) x - deriv (Q t) x • V.u t x

/-- Fixed point in the two retained sectors on a smooth restriction of d.
The leading coefficient has a continuous initial trace. No interior
differentiability or continuity is assumed. -/
structure Solution (d : Data) (ξ C : Field) (g : ℂ → ℂ) (a : ℝ → ℂ)
    (β γ η T : ℝ) (U : Jet) : Prop where
  window : SmoothWindow d ξ C T
  modelled : Modelled U d.Q β γ η T
  forcing : Modelled (force g U) d.Q β γ η T
  trace : ∀ x, ContinuousWithinAt U.u.uncurry {p | p.1 ∈ Ico 0 T} (0,x)
  periodic : ∀ t ∈ Ico 0 T, Function.Periodic (U.u t) (2*π)
  equation : ∃ w, Reconstructs (force g U) ξ C d.Q (γ-β) T w ∧
    Projected U (force g U) d.Q a w T

/-- The higher coefficients need only agree at positive times. -/
def Agree (U V : Jet) (T : ℝ) : Prop :=
  (∀ t ∈ Ico 0 T, U.u t = V.u t) ∧
    ∀ t ∈ Ioo 0 T, U.h t = V.h t ∧ U.a t = V.a t

theorem Solution.mild (h : Solution d ξ C g a β γ η T U) (hr : Range β γ η) :
    Mild U.u T a (reaction ξ C g U.u) := by
  obtain ⟨w,hw,hp⟩ := h.equation
  have hm : Mild U.u T a w :=
    ⟨h.modelled.continuous hr h.window.continuous h.trace, h.periodic,
      fun t ht x => congrFun (hp.value t ht) x⟩
  apply hm.restrict_source le_rfl
  intro t ht
  rw [hw.unique hr t ht]
  funext x
  simp only [Jet.diagonal, force, reaction, hp.noise t ht]

theorem Solution.agree_lift (h : Solution d ξ C g a β γ η T U)
    (hu : ∀ t ∈ Ico 0 T, U.u t = u t) : Agree U (lift d.Q g u) T := by
  obtain ⟨w,_,hp⟩ := h.equation
  refine ⟨hu, ?_⟩
  intro t ht
  have ht' := Ioo_subset_Ico_self ht
  constructor
  · rw [hp.noise t ht]
    simp only [force, lift, hu t ht']
  · funext x
    rw [hp.space t ht x, ← hp.value t ht']
    simp only [force, lift, hu t ht']

/-- Converse reduction, including all of the weighted estimates. -/
theorem lift_solution (hr : Range β γ η) (hd : SmoothWindow d ξ C T)
    (hg : ContDiff ℝ ∞ g) (hu : ContDiffOn ℝ ∞ u.uncurry {p | p.1 < T})
    (hm : Mild u T a (reaction ξ C g u)) :
    Solution d ξ C g a β γ η T (lift d.Q g u) := by
  have hs := smooth_lift hu hd.potential hg
  have hf := (hs.forcing hg).modelled hd.potential hr
  have he (t : ℝ) (ht : t ∈ Ico 0 T) : u t = duhamel a (reaction ξ C g u) t :=
    funext (hm.duhamel t ht)
  refine ⟨hd,hs.modelled hd.potential hr,hf,?_,
    hm.periodic, reaction ξ C g u, reconstruct hr hd hf, he, fun _ _ => rfl, ?_⟩
  · intro x
    by_cases ht : 0 < T
    · exact hm.continuous (x := (0,x)) ⟨le_rfl,ht⟩
    · have hset : {p : ℝ × ℝ | p.1 ∈ Ico 0 T} = ∅ :=
        Set.eq_empty_of_forall_notMem fun _ hp => ht (hp.1.trans_lt hp.2)
      rw [hset]
      simp [ContinuousWithinAt]
  · intro t ht x
    rw [← he t (Ioo_subset_Ico_self ht)]
    rfl

end GPAM.Six
