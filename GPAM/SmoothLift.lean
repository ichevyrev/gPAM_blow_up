module

public import GPAM.JetCoefficients
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Smooth dependence of each coefficient on the base point, without
differentiating a recursively defined function. -/

@[expose] public section
noncomputable section

open scoped ContDiff Classical
namespace GPAM.Lift.Grading

open Symbols Forest

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {z : E}

private theorem smooth_apply {n : ℕ} {u : E → ℂ [×n]→L[ℝ] ℂ}
    {v : E → Fin n → ℂ} (hu : ContDiffAt ℝ ∞ u z)
    (hv : ∀ i, ContDiffAt ℝ ∞ (fun w => v w i) z) :
    ContDiffAt ℝ ∞ (fun w => u w (v w)) z := by
  induction n with
  | zero =>
    let L := (continuousMultilinearCurryFin0 ℝ ℂ ℂ).toContinuousLinearEquiv.toContinuousLinearMap
    have he : (fun w => u w (v w)) = L ∘ u := by
      funext w
      rw [Subsingleton.elim (v w) (0 : Fin 0 → ℂ)]
      rfl
    rw [he]
    exact L.contDiff.contDiffAt.comp z hu
  | succ n ih =>
    let L := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => ℂ) ℂ
      ).toContinuousLinearEquiv.toContinuousLinearMap
    have hh := (L.contDiff.contDiffAt.comp z hu).clm_apply (hv 0)
    have hi := ih (v := fun w => Fin.tail (v w)) hh (fun i => hv i.succ)
    have he : (fun w => u w (v w)) =
        fun w => ((L ∘ u) w (v w 0)) (Fin.tail (v w)) := by
      funext w
      change _ = (u w).curryLeft _ _
      rw [ContinuousMultilinearMap.curryLeft_apply, Fin.cons_self_tail]
    rw [he]
    exact hi

variable (d : Grading) {g : ℂ → ℂ} {U : E → Jet}

theorem taylor_smooth (hg : ContDiff ℝ ∞ g) (hu : ∀ a, ContDiffAt ℝ ∞ (fun w => U w a) z)
    (b : Forest) : ContDiffAt ℝ ∞ (fun w => d.taylor g (U w) b) z := by
  have hh : ContDiffAt ℝ ∞ (fun w => d.higher g (U w) b) z := by
    unfold higher
    refine ContDiffAt.sum fun n _ => ContDiffAt.sum fun a _ => ?_
    by_cases h : (∏ i, a i) = b
    · simp only [ite_eq_left h]
      apply ContDiffAt.const_smul
      exact smooth_apply (u := fun w => iteratedFDeriv ℝ n g (U w 1))
        (v := fun w i => U w (a i))
        ((hg.iteratedFDeriv_right (by simp)).contDiffAt.comp z (hu 1)) (fun i => hu (a i))
    simp only [ite_eq_right h]
    exact contDiffAt_const
  unfold taylor
  by_cases hb : degree d.β b < d.γ
  · simp only [ite_eq_left hb]
    apply ContDiffAt.add _ hh
    by_cases he : b = 1
    · simp only [ite_eq_left he]
      exact hg.contDiffAt.comp z (hu 1)
    simp only [ite_eq_right he]
    exact ((hg.fderiv_right (by simp)).contDiffAt.comp z (hu 1)).clm_apply (hu b)
  simp only [ite_eq_right hb]
  exact contDiffAt_const

theorem integrated_smooth (hg : ContDiff ℝ ∞ g) (hu : ∀ a, ContDiffAt ℝ ∞ (fun w => U w a) z)
    (b : Forest) : ContDiffAt ℝ ∞ (fun w => d.integrated g (U w) b) z := by
  unfold integrated
  by_cases hb : degree d.β b < d.γ
  · simp only [ite_eq_left hb]
    refine ContDiffAt.sum fun a _ => ?_
    by_cases ha : integrate a = b
    · simp only [ite_eq_left ha]
      exact d.taylor_smooth hg hu a
    simp only [ite_eq_right ha]
    exact contDiffAt_const
  simp only [ite_eq_right hb]
  exact contDiffAt_const

variable {D : E → Forest → ℝ} {v dx : E → ℂ}

theorem update_smooth (hg : ContDiff ℝ ∞ g) (hD : ∀ a, ContDiffAt ℝ ∞ (fun w => D w a) z)
    (hv : ContDiffAt ℝ ∞ v z) (hx : ContDiffAt ℝ ∞ dx z)
    (hu : ∀ a, ContDiffAt ℝ ∞ (fun w => U w a) z) (b : Forest) :
    ContDiffAt ℝ ∞ (fun w => d.update g (D w) (v w) (dx w) (U w) b) z := by
  unfold update
  refine (ContDiffAt.add ?_ ?_).add (d.integrated_smooth hg hu b)
  · by_cases hb : b = 1
    · simp only [ite_eq_left hb]
      exact hv
    simp only [ite_eq_right hb]
    exact contDiffAt_const
  by_cases hb : b = space
  · simp only [ite_eq_left hb, slope]
    refine hx.sub (ContDiffAt.sum fun a _ => ?_)
    by_cases ha : degree d.β a ≤ 1
    · simp only [ite_eq_left ha]
      exact (hD a).smul (d.integrated_smooth hg hu a)
    simp only [ite_eq_right ha]
    exact contDiffAt_const
  simp only [ite_eq_right hb]
  exact contDiffAt_const

def jet (g : ℂ → ℂ) (D : Forest → ℝ) (v dx : ℂ) :=
  (d.exists_unique_jet g D v dx).exists.choose

theorem jet_eq (g : ℂ → ℂ) (D : Forest → ℝ) (v dx : ℂ) :
    d.jet g D v dx = d.update g D v dx (d.jet g D v dx) :=
  (d.exists_unique_jet g D v dx).exists.choose_spec

theorem jet_smooth (hg : ContDiff ℝ ∞ g) (hD : ∀ a, ContDiffAt ℝ ∞ (fun w => D w a) z)
    (hv : ContDiffAt ℝ ∞ v z) (hx : ContDiffAt ℝ ∞ dx z) (b : Forest) :
    ContDiffAt ℝ ∞ (fun w => d.jet g (D w) (v w) (dx w) b) z := by
  let V (w : E) := d.jet g (D w) (v w) (dx w)
  refine d.degree_wf.induction (C := fun a => ContDiffAt ℝ ∞ (fun w => V w a) z) b ?_
  intro a ih
  let R (w : E) (c : Forest) := if degree d.β c < degree d.β a then V w c else 0
  have hr (c : Forest) : ContDiffAt ℝ ∞ (fun w => R w c) z := by
    unfold R
    by_cases hc : degree d.β c < degree d.β a
    · simp only [ite_eq_left hc]
      exact ih c hc
    simp only [ite_eq_right hc]
    exact contDiffAt_const
  have he : (fun w => V w a) = fun w => d.update g (D w) (v w) (dx w) (R w) a := by
    funext w
    exact (congrFun (d.jet_eq g (D w) (v w) (dx w)) a).trans
      (d.update_congr g (D w) (v w) (dx w) (fun c hc => (ite_eq_left hc).symm))
  rw [he]
  exact d.update_smooth hg hD hv hx hr a

end GPAM.Lift.Grading
