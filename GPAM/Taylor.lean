module

public import GPAM.Symbols
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Fintype.Pi

/-!
# Taylor substitution at a point

The coefficient of a forest is a vector in the real plane. Higher Taylor
terms use ordered lists of nonconstant factors, with the usual factorial
denominator. All sums and products are finite.
-/

@[expose] public section
noncomputable section

open Set
open scoped Classical
namespace GPAM.Lift

open Symbols Forest

structure Grading where
  β : ℝ
  γ : ℝ
  singular : 1 < β
  above : β < γ
  below : γ < 2

abbrev Jet := Forest → ℂ

namespace Grading

variable (d : Grading)

theorem subcritical : d.β < 2 := d.above.trans d.below

theorem alpha_pos : 0 < 2 - d.β := sub_pos.mpr d.subcritical

theorem gamma_pos : 0 < d.γ := by linarith [d.singular, d.above]

def sector : Finset Forest := (finite_degree_le d.subcritical d.γ).toFinset

@[simp] theorem mem_sector (a : Forest) : a ∈ d.sector ↔ degree d.β a ≤ d.γ := by
  simp [sector]

def order : ℕ := ⌈d.γ / (2 - d.β)⌉₊

theorem enough_terms : d.γ < (d.order + 1 : ℝ) * (2 - d.β) := by
  rw [← div_lt_iff₀ d.alpha_pos]
  exact (Nat.le_ceil _).trans_lt (lt_add_one _)

def lists (n : ℕ) := Fintype.piFinset (fun _ : Fin n => d.sector.erase 1)

theorem list_ne_one {n : ℕ} {a : Fin n → Forest} (ha : a ∈ d.lists n) (i : Fin n) :
    a i ≠ 1 :=
  (Finset.mem_erase.mp (Fintype.mem_piFinset.mp ha i)).1

theorem product_degree {n : ℕ} (a : Fin n → Forest) (s : Finset (Fin n)) :
    degree d.β (∏ i ∈ s, a i) = ∑ i ∈ s, degree d.β (a i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, degree_mul, ih]

theorem factor_le {n : ℕ} (a : Fin n → Forest) (i : Fin n) :
    degree d.β (a i) ≤ degree d.β (∏ j, a j) := by
  rw [d.product_degree]
  exact Finset.single_le_sum (f := fun j => degree d.β (a j))
    (fun j _ => degree_nonneg d.subcritical _) (Finset.mem_univ _)

theorem product_cost {n : ℕ} {a : Fin n → Forest} (ha : a ∈ d.lists n) :
    n ≤ cost (∏ i, a i) := by
  have aux (s : Finset (Fin n)) : s.card ≤ cost (∏ i ∈ s, a i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      have hn := mt cost_eq_zero.mp (d.list_ne_one ha i)
      rw [Finset.card_insert_of_notMem hi, Finset.prod_insert hi, cost_mul]
      omega
  simpa using aux Finset.univ

/-- Terms of Taylor order two and higher before the homogeneity projection. -/
def higher (g : ℂ → ℂ) (U : Jet) (b : Forest) : ℂ :=
  ∑ n ∈ Finset.Icc 2 d.order, ∑ a ∈ d.lists n,
    if (∏ i, a i) = b then
      (n.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ n g (U 1) (fun i => U (a i))
    else 0

def taylor (g : ℂ → ℂ) (U : Jet) (b : Forest) : ℂ :=
  if degree d.β b < d.γ then
    (if b = 1 then g (U 1) else fderiv ℝ g (U 1) (U b)) + d.higher g U b
  else 0

theorem higher_vanish (g : ℂ → ℂ) (U : Jet) {b : Forest} (hb : cost b ≤ 1) :
    d.higher g U b = 0 := by
  refine Finset.sum_eq_zero fun n hn => Finset.sum_eq_zero fun a ha => ?_
  have h₂ := (Finset.mem_Icc.mp hn).1
  have hl := d.product_cost ha
  exact ite_eq_right (fun he => by rw [he] at hl; omega)

theorem taylor_constant (g : ℂ → ℂ) (U : Jet) :
    d.taylor g U 1 = g (U 1) := by
  rw [taylor, degree_one, ite_eq_left d.gamma_pos, ite_eq_left (rfl : (1 : Forest) = 1), d.higher_vanish g U (by simp), add_zero]

theorem taylor_noise (g : ℂ → ℂ) (U : Jet) :
    d.taylor g U (integrate 1) = fderiv ℝ g (U 1) (U (integrate 1)) := by
  have hn : integrate 1 ≠ 1 := fun h => by simpa using congrArg cost h
  have hl : degree d.β (integrate 1) < d.γ := by
    rw [degree_integrate, degree_one]
    linarith [d.singular, d.above]
  rw [taylor, ite_eq_left hl, ite_eq_right hn, d.higher_vanish g U (by simp), add_zero]

theorem taylor_congr (g : ℂ → ℂ) {U V : Jet} {b : Forest}
    (h : ∀ a, degree d.β a ≤ degree d.β b → U a = V a) :
    d.taylor g U b = d.taylor g V b := by
  have hu := h 1 (by rw [degree_one]; exact degree_nonneg d.subcritical b)
  have he : d.higher g U b = d.higher g V b := by
    unfold higher
    refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun a _ => ?_
    split
    · next ha =>
      have hs : (fun i => U (a i)) = fun i => V (a i) :=
        funext fun i => h _ (ha ▸ d.factor_le a i)
      rw [hs, hu]
    · rfl
  rw [taylor, taylor, he, hu, h b le_rfl]

end Grading
end GPAM.Lift
