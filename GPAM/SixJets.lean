module

public import GPAM.Negative
public import GPAM.Gaussian

/-!
# The two sectors at the small cutoff

The same triple of coefficient fields describes a solution and a forcing.
Multiplication by Ξ shifts all degrees, the regularity and the weight by
−β, so the two weighted norms have identical exponents.
-/

@[expose] public section
noncomputable section

open Set Real
namespace GPAM.Six
open Negative Symbols

structure Range (β γ η : ℝ) : Prop where
  lower : 1 < β
  upper : β < 4/3
  regularity : β < γ
  cutoff : γ < 2 * (2-β)
  weight : 0 < η
  initial : η < 2-β

variable {β γ η : ℝ}

def retained (ρ : Forest) : Prop :=
  ρ = 1 ∨ ρ = Forest.space ∨ ρ = Forest.integrate 1

/-- Classify the two sectors in the full one-noise grammar, including
the integration symbols which survive projection. -/
structure Cutoffs (β γ : ℝ) : Prop where
  solution : ∀ ρ, Symbol.degree β (.solution ρ) < γ ↔ retained ρ
  forcing : ∀ ρ, Symbol.degree β (.noise ρ) < γ - β ↔ retained ρ
  negative : ∀ ρ, retained ρ ↔ Symbol.degree β (.noise ρ) < 0
  integral : ∀ ρ, Forest.degree β (Forest.integrate ρ) < γ ↔ ρ = 1

theorem Range.cutoffs (h : Range β γ η) : Cutoffs β γ := by
  have hb := h.lower
  have hg := h.regularity
  have hc := h.cutoff
  have hr (ρ : Forest) : Forest.degree β ρ < γ ↔ retained ρ := by
    constructor
    · intro hd
      apply Forest.cases_of_cost_le_one
      by_contra! hcost
      have h₂ : (2 : ℝ) ≤ ρ.cost := by exact_mod_cast (show 2 ≤ ρ.cost by omega)
      have hd' := Forest.cost_mul_le_degree β ρ
      rw [min_eq_right (by linarith : 2 - β ≤ 1)] at hd'
      linarith [mul_le_mul_of_nonneg_right h₂ (show 0 ≤ 2 - β by linarith)]
    · rintro (rfl | rfl | rfl) <;> simp only [Forest.degree_space,
        Forest.degree_integrate, Forest.degree_one] <;> linarith
  refine ⟨hr, fun ρ => (sub_lt_sub_iff_right β).trans (hr ρ),
    fun ρ => (Symbol.noise_degree_neg_iff hb h.upper ρ).symm, ?_⟩
  intro ρ
  constructor
  · intro hd
    by_contra hn
    have hc₁ : 1 ≤ ρ.cost := Nat.one_le_iff_ne_zero.mpr (mt Forest.cost_eq_zero.mp hn)
    have hc₂ : (1 : ℝ) ≤ ρ.cost := by exact_mod_cast hc₁
    have hh := Forest.cost_mul_le_degree β ρ
    rw [min_eq_right (by linarith : 2 - β ≤ 1)] at hh
    rw [Forest.degree_integrate] at hd
    linarith [mul_le_mul_of_nonneg_right hc₂ (show 0 ≤ 2 - β by linarith)]
  · rintro rfl
    exact (hr _).mpr (Or.inr (Or.inr rfl))

abbrev State := ℝ → ℝ → ℂ

/-- Coefficients in the order 1, IΞ, X or Ξ, (IΞ)Ξ, XΞ. -/
structure Jet where
  u : State
  h : State
  a : State

/-- The constant coefficient after re-expansion from (s,y) to (t,x). -/
def Jet.expand (U : Jet) (Q : Field) (s y t x : ℝ) : ℂ :=
  U.u s y + (Q t x - Q s y) • U.h s y + (x-y) • U.a s y

def radius (t : ℝ) := min 1 (√t)

/-- The time boundary is at zero. We multiply through by the positive
powers of the distance to the boundary. All estimates are local on the
spatial cover and uniform up to the initial time. -/
structure OnCylinder (U : Jet) (Q : Field) (β γ η S R C : ℝ) : Prop where
  size : ∀ t ∈ Ioc 0 S, ∀ x ∈ Icc (-R) R,
    ‖U.u t x‖ ≤ C ∧ radius t ^ (2-β-η) * ‖U.h t x‖ ≤ C ∧
    radius t ^ (1-η) * ‖U.a t x‖ ≤ C
  increments : ∀ t ∈ Ioc 0 S, ∀ x ∈ Icc (-R) R, ∀ s ∈ Ioc 0 S, ∀ y ∈ Icc (-R) R,
    let d := parabolicDist t x s y
    let r := min (radius t) (radius s)
    d ≤ r →
      r ^ (γ-η) * ‖U.u t x - U.expand Q s y t x‖ ≤ C * d ^ γ ∧
      r ^ (γ-η) * ‖U.h t x - U.h s y‖ ≤ C * d ^ (γ-(2-β)) ∧
      r ^ (γ-η) * ‖U.a t x - U.a s y‖ ≤ C * d ^ (γ-1)

def Modelled (U : Jet) (Q : Field) (β γ η T : ℝ) : Prop :=
  ∀ S < T, ∀ R : ℝ, ∃ C : ℝ, 0 < C ∧ OnCylinder U Q β γ η S R C

/-- Taylor expansion followed by multiplication by the single driver. -/
def force (g : ℂ → ℂ) (U : Jet) : Jet where
  u t x := g (U.u t x)
  h t x := fderiv ℝ g (U.u t x) (U.h t x)
  a t x := fderiv ℝ g (U.u t x) (U.a t x)

/-- Spatial Taylor coefficient after removing the integrated noise. -/
def lift (Q : Field) (g : ℂ → ℂ) (u : State) : Jet where
  u := u
  h t x := g (u t x)
  a t x := deriv (u t) x - deriv (Q t) x • g (u t x)

end GPAM.Six
