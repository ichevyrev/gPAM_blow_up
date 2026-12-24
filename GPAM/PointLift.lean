module

public import GPAM.Taylor

/-!
# Pointwise lift of a prescribed value and spatial derivative

At this stage the input D is the spatial derivative on the diagonal of
each integrated basis symbol of degree at most one. Nothing is assumed
about how D depends on the base point.
-/

@[expose] public section
noncomputable section

open scoped Classical
namespace GPAM.Lift.Grading

open Symbols Forest

variable (d : Grading)

/-- The coefficient of an integrated forest b in J. The taylor array is
indexed before appending Ξ. Integration then increases its degree by 2−β. -/
def integrated (g : ℂ → ℂ) (U : Jet) (b : Forest) : ℂ :=
  if degree d.β b < d.γ then
    ∑ a ∈ d.sector, if integrate a = b then d.taylor g U a else 0
  else 0

def slope (g : ℂ → ℂ) (D : Forest → ℝ) (dx : ℂ) (U : Jet) : ℂ :=
  dx - ∑ b ∈ d.sector, if degree d.β b ≤ 1 then D b • d.integrated g U b else 0

/-- The right hand side of the triangular equations for U. -/
def update (g : ℂ → ℂ) (D : Forest → ℝ) (v dx : ℂ) (U : Jet) (b : Forest) : ℂ :=
  (if b = 1 then v else 0) +
  (if b = space then d.slope g D dx U else 0) + d.integrated g U b

theorem integrated_congr (g : ℂ → ℂ) {U V : Jet} {b : Forest}
    (h : ∀ a, degree d.β a < degree d.β b → U a = V a) :
    d.integrated g U b = d.integrated g V b := by
  unfold integrated
  split
  · refine Finset.sum_congr rfl fun a _ => ?_
    split
    · next he =>
      apply d.taylor_congr
      intro c hc
      apply h
      rw [← he, degree_integrate]
      exact hc.trans_lt (lt_add_of_pos_right _ d.alpha_pos)
    · rfl
  · rfl

theorem update_congr (g : ℂ → ℂ) (D : Forest → ℝ) (v dx : ℂ) {U V : Jet} {b : Forest}
    (h : ∀ a, degree d.β a < degree d.β b → U a = V a) :
    d.update g D v dx U b = d.update g D v dx V b := by
  rw [update, update, d.integrated_congr g h]
  by_cases hb : b = space
  · subst b
    rw [degree_space] at h
    have hs : d.slope g D dx U = d.slope g D dx V := by
      unfold slope
      congr 1
      refine Finset.sum_congr rfl fun c _ => ?_
      split
      · next hc => rw [d.integrated_congr g (b := c) (fun a ha => h a (ha.trans_le hc))]
      · rfl
    rw [hs]
  simp [hb]

private def ancestors (b : Forest) : Finset Forest :=
  (finite_degree_le d.subcritical (degree d.β b)).toFinset

private theorem smaller {a b : Forest} (h : degree d.β a < degree d.β b) :
    (d.ancestors a).card < (d.ancestors b).card := by
  have he (c v : Forest) : v ∈ d.ancestors c ↔ degree d.β v ≤ degree d.β c := by
    simp [ancestors]
  refine Finset.card_lt_card ⟨fun v hv => (he b v).mpr (((he a v).mp hv).trans h.le), ?_⟩
  exact fun h' => h.not_ge ((he a b).mp (h' ((he b b).mpr le_rfl)))

theorem degree_wf : WellFounded (fun a b => degree d.β a < degree d.β b) :=
  Subrelation.wf (fun h => d.smaller h) (measure (fun a => (d.ancestors a).card)).wf

/-- The input dx can be used without knowing the slope beforehand, even
when integrated symbols of degree exactly one are present. -/
theorem exists_unique_jet (g : ℂ → ℂ) (D : Forest → ℝ) (v dx : ℂ) :
    ∃! U : Jet, U = d.update g D v dx U := by
  let step (b : Forest) (old : (a : Forest) → degree d.β a < degree d.β b → ℂ) :=
    d.update g D v dx (fun a => if h : degree d.β a < degree d.β b then old a h else 0) b
  let U := d.degree_wf.fix (C := fun _ => ℂ) step
  have hu : U = d.update g D v dx U := by
    funext b
    change d.degree_wf.fix step b = _
    rw [WellFounded.fix_eq]
    exact d.update_congr g D v dx (fun a ha => dite_eq_left ha)
  refine ⟨U, hu, fun V hv => ?_⟩
  funext b
  refine d.degree_wf.induction (C := fun c => V c = U c) b ?_
  intro c ih
  exact (congrFun hv c).trans ((d.update_congr g D v dx ih).trans (congrFun hu c).symm)

theorem integrated_constant (g : ℂ → ℂ) (U : Jet) : d.integrated g U 1 = 0 := by
  unfold integrated
  split
  · refine Finset.sum_eq_zero fun a _ => ite_eq_right ?_
    intro h
    simpa using congrArg cost h
  · rfl

theorem integrated_noise (g : ℂ → ℂ) (U : Jet) :
    d.integrated g U (integrate 1) = g (U 1) := by
  have hl : degree d.β (integrate 1) < d.γ := by
    rw [degree_integrate, degree_one]
    linarith [d.singular, d.above]
  rw [integrated, ite_eq_left hl, Finset.sum_eq_single_of_mem 1
    ((d.mem_sector 1).mpr (by rw [degree_one]; exact d.gamma_pos.le))]
  · rw [ite_eq_left (rfl : integrate 1 = integrate 1), d.taylor_constant]
  intro a _ ha
  refine ite_eq_right (fun h => ha (cost_eq_zero.mp ?_))
  simpa using congrArg cost h

theorem low_coefficients {g : ℂ → ℂ} {D : Forest → ℝ} {v dx : ℂ} {U : Jet}
    (h : U = d.update g D v dx U) :
    U 1 = v ∧ U (integrate 1) = g v := by
  have h₁ : (1 : Forest) ≠ space := fun e => by simpa using congrArg cost e
  have h₂ : integrate 1 ≠ (1 : Forest) := fun e => by simpa using congrArg cost e
  have h₃ : integrate 1 ≠ space := fun e => by simpa using congrArg counts e
  have hc : U 1 = v := by
    simpa only [update, ite_true, ite_eq_right h₁, add_zero,
      d.integrated_constant] using congrFun h 1
  refine ⟨hc, ?_⟩
  simpa only [update, ite_eq_right h₂, ite_eq_right h₃, zero_add, d.integrated_noise, hc]
    using congrFun h (integrate 1)

/-- Applying the two nonzero diagonal evaluations to the lifted forcing. -/
def diagonal (g : ℂ → ℂ) (U : Jet) (ξ C : ℝ) : ℂ :=
  ξ • d.taylor g U 1 - C • d.taylor g U (integrate 1)

theorem diagonal_eq {g : ℂ → ℂ} {D : Forest → ℝ} {v dx : ℂ} {U : Jet}
    (h : U = d.update g D v dx U) (ξ C : ℝ) :
    d.diagonal g U ξ C = ξ • g v - C • fderiv ℝ g v (g v) := by
  obtain ⟨hc,hi⟩ := d.low_coefficients h
  rw [diagonal, d.taylor_constant, d.taylor_noise, hc, hi]

end GPAM.Lift.Grading
