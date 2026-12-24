module

public import GPAM.PointLift

/-! Exact coefficients of the pointwise lift, including at integer degrees. -/

@[expose] public section
noncomputable section

open scoped Classical
namespace GPAM.Symbols

/-- The immediate integrated factors, ignoring polynomial factors. -/
def Raw.children : Raw → Multiset Forest
  | .unit | .time | .space => 0
  | .mul a b => a.children + b.children
  | .integrate a => {⟦a⟧}

theorem Raw.Rel.children_eq {a b : Raw} (h : Raw.Rel a b) : a.children = b.children := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
  | mul _ _ ih ih' => rw [Raw.children, Raw.children, ih, ih']
  | integrate h _ => exact congrArg (fun x : Forest => ({x} : Multiset Forest)) (Quotient.sound h)
  | assoc => exact add_assoc _ _ _
  | comm => exact add_comm _ _
  | unit_mul => exact zero_add _

def Forest.children : Forest → Multiset Forest :=
  Quotient.lift Raw.children (fun _ _ h => Raw.Rel.children_eq h)

@[simp] theorem Forest.children_integrate (a : Forest) : (integrate a).children = {a} :=
  Quotient.inductionOn a fun _ => rfl

theorem Forest.integrate_injective : Function.Injective integrate := by
  intro a b h
  simpa using congrArg children h

end GPAM.Symbols

namespace GPAM.Lift.Grading
open Symbols Forest

variable (d : Grading)

theorem higher_order_vanish {n : ℕ} (hn : d.order < n)
    {a : Fin n → Forest} (ha : a ∈ d.lists n) : d.γ < degree d.β (∏ i, a i) := by
  have hc := (Nat.succ_le_of_lt hn).trans (d.product_cost ha)
  have hc' : (d.order : ℝ) + 1 ≤ (cost (∏ i, a i) : ℝ) := by exact_mod_cast hc
  have he := cost_mul_le_degree d.β (∏ i, a i)
  rw [min_eq_right (by linarith [d.singular] : 2 - d.β ≤ 1)] at he
  exact d.enough_terms.trans_le ((mul_le_mul_of_nonneg_right hc' d.alpha_pos.le).trans he)

theorem integrated_at (g : ℂ → ℂ) (U : Jet) (a : Forest)
    (ha : degree d.β (integrate a) < d.γ) :
    d.integrated g U (integrate a) = d.taylor g U a := by
  have hl : degree d.β a < degree d.β (integrate a) := by
    rw [degree_integrate]
    exact lt_add_of_pos_right _ d.alpha_pos
  rw [integrated, ite_eq_left ha, Finset.sum_eq_single_of_mem a
    ((d.mem_sector a).mpr (hl.trans ha).le)]
  · exact ite_eq_left rfl
  exact fun b _ hb => ite_eq_right (fun he => hb (integrate_injective he))

theorem integrated_space (g : ℂ → ℂ) (U : Jet) : d.integrated g U space = 0 := by
  unfold integrated
  split
  · refine Finset.sum_eq_zero fun a _ => ite_eq_right ?_
    intro h
    have := congrArg (fun b => b.counts.2) h
    simp at this
  · rfl

theorem jet_coefficients {g : ℂ → ℂ} {D : Forest → ℝ} {v dx : ℂ} {U : Jet}
    (h : U = d.update g D v dx U) :
    U 1 = v ∧ U space = d.slope g D dx U ∧
    (∀ a, degree d.β (integrate a) < d.γ → U (integrate a) = d.taylor g U a) ∧
    ∀ b, d.γ ≤ degree d.β b → U b = 0 := by
  refine ⟨(d.low_coefficients h).1, ?_, ?_, ?_⟩
  · have hs : space ≠ 1 := fun e => by simpa using congrArg cost e
    simpa only [update, ite_eq_right hs, ite_true, d.integrated_space, zero_add, add_zero]
      using congrFun h space
  · intro a ha
    have h₁ : integrate a ≠ 1 := fun e => by simpa using congrArg cost e
    have h₂ : integrate a ≠ space := by
      intro he
      have := congrArg (fun b => b.counts.2) he
      simp at this
    simpa only [update, ite_eq_right h₁, ite_eq_right h₂, zero_add, d.integrated_at g U a ha]
      using congrFun h (integrate a)
  intro b hb
  have h₁ : b ≠ 1 := fun he => d.gamma_pos.not_ge (by simpa [he] using hb)
  have h₂ : b ≠ space := by
    intro he
    rw [he, degree_space] at hb
    linarith [d.singular, d.above]
  simpa only [update, ite_eq_right h₁, ite_eq_right h₂, integrated, ite_eq_right hb.not_gt,
    zero_add] using congrFun h b

end GPAM.Lift.Grading
