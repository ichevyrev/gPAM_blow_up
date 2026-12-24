module

public import GPAM.UniformRegrading
public import GPAM.IntegratedColumns

/-!
# The first nested forcing symbol of Remark 4.4

The spatial Taylor term is restored precisely at β ≥ 3/2. All identities
below use the same forest change of basis as the finite-cutoff construction.
-/

@[expose] public section
noncomputable section

open Real Set
namespace GPAM.Symbols.Regrading
open Forest

def doubleIntegral := integrate (integrate 1)

@[simp] theorem double_degree (p : ℝ) : degree p doubleIntegral = 4-2*p := by
  simp [doubleIntegral]
  ring

@[simp] theorem nested_degree (p : ℝ) :
    Symbol.degree p (.noise doubleIntegral) = 4-3*p := by
  simp [Symbol.degree]
  ring

theorem nested_threshold (p : ℝ) :
    Symbol.degree p (.noise doubleIntegral) ≤ 0 ↔ 4/3 ≤ p := by
  rw [nested_degree]
  constructor <;> intro <;> linarith

theorem nested_cutoff {β γ : ℝ} (hb : 4/3 ≤ β) (hg : β < γ) :
    Symbol.degree β (.noise doubleIntegral) < γ-β := by
  exact ((nested_threshold _).mpr hb).trans_lt (sub_pos.mpr hg)

private theorem restored_only_space {p β : ℝ} (hp : 1 < p) (hβ : β < 2)
    (J : Forest → Series) {b : Forest}
    (h : b ∈ (restored p (degree β doubleIntegral) J (basis (integrate 1))).coeff.support) :
    b = space := by
  obtain ⟨hj,hlo⟩ := mem_restored.mp h
  obtain ⟨hc,a,ha,hu⟩ := mem_oldJet hj
  have ha' : a = integrate 1 := by
    classical
    change a ∈ (Finsupp.single (integrate 1) (1 : ℝ)).support at ha
    simpa using ha
  rw [ha'] at hu
  change (b.counts.1 : ℝ) < degree p doubleIntegral at hu
  rw [double_degree] at hu hlo
  have hc' : b.counts.1 ≤ 1 := by
    have hl : (b.counts.1 : ℝ) < 2 := by linarith
    have : b.counts.1 < 2 := by exact_mod_cast hl
    omega
  rcases cases_of_cost_le_one (ρ := b) (by simp [cost,hc,hc']) with rfl|e|rfl
  · simp at hlo
    linarith
  · exact e
  · simp at hc

/-- Explicit action of the algebra automorphism on the first nested tree,
including the integer degree at β = 3/2. -/
theorem nested_change {p β : ℝ} (hp : 1 < p) (hp' : p < 4/3) (hβ : β < 2)
    (J : Forest → Series) :
    regrade p β J (basis doubleIntegral) = basis doubleIntegral +
      (if 3/2 ≤ β then (J (integrate 1)).coeff space else 0) • basis space := by
  unfold doubleIntegral
  rw [regrade_integrate,fix_integrated_noise hp hβ,graft_basis]
  congr 1
  classical
  apply (MonoidAlgebra.coeffLinearEquiv ℝ).injective
  change (restored p (degree β doubleIntegral) J (basis (integrate 1))).coeff =
    ((if 3/2 ≤ β then (J (integrate 1)).coeff space else 0) • basis space).coeff
  ext b
  rw [MonoidAlgebra.coeff_smul]
  change _ = (if 3/2 ≤ β then (J (integrate 1)).coeff space else 0) •
    (Finsupp.single space (1 : ℝ)) b
  by_cases hb : b = space
  · subst b
    have h₀ : (1:ℝ) < degree p (integrate (integrate 1)) := by
      change (1:ℝ) < degree p doubleIntegral
      rw [double_degree]
      linarith
    simp only [restored,oldJet,extend_basis,jetBelow,
      MonoidAlgebra.coeff_sub,MonoidAlgebra.coeff_ofCoeff,Finsupp.sub_apply,
      Finsupp.filter_apply,Finsupp.single_eq_same,counts_space,Nat.cast_one,
      double_degree,smul_eq_mul,mul_one,true_and,h₀,ite_true]
    split_ifs <;> linarith
  rw [Finsupp.single_eq_of_ne hb,smul_zero]
  exact not_ne_iff.mp (fun hn => hb (restored_only_space hp hβ J (Finsupp.mem_support_iff.mpr hn)))

end GPAM.Symbols.Regrading
