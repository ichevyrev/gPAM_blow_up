module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Ring.Units

/-!
# The change of state variables in §2.3

The field `V` here includes the cutoff. The uniform derivative bound makes
`x ↦ x + V x` a global homeomorphism by the contraction principle, and the same
bound ensures invertibility of each linearization by the Neumann series.
-/

public section

open scoped NNReal ContDiff

namespace GPAM

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {V : E → E}

/-- A smooth perturbation of the identity with derivative bounded by one half
is a global diffeomorphism of a real Banach space. -/
theorem exists_smooth_inverse_add (hV : ContDiff ℝ ∞ V)
    (hsmall : ∀ x, ‖fderiv ℝ V x‖ ≤ 1 / 2) :
    ∃ ψ : E → E, ContDiff ℝ ∞ ψ ∧ (∀ x, ψ (x + V x) = x) ∧ (∀ y, ψ y + V (ψ y) = y) := by
  have hd := hV.differentiable (by simp)
  have hL : LipschitzWith (1 / 2) V := by
    apply lipschitzWith_of_nnnorm_fderiv_le hd
    intro x
    exact NNReal.coe_le_coe.mp (by simpa using hsmall x)
  let I := ContinuousLinearEquiv.refl ℝ E
  have ha : ApproximatesLinearOn (fun x ↦ x + V x) (I : E →L[ℝ] E) Set.univ (1 / 2) := by
    apply LipschitzOnWith.approximatesLinearOn
    have heq : (fun x ↦ x + V x) - ⇑(I : E →L[ℝ] E) = V := by
      ext x
      exact add_sub_cancel_left x (V x)
    rw [heq]
    exact hL.lipschitzOnWith
  have hc : Subsingleton E ∨ (1 / 2 : ℝ≥0) < ‖(I.symm : E →L[ℝ] E)‖₊⁻¹ := by
    rcases subsingleton_or_nontrivial E with h | h
    · exact Or.inl h
    right
    change (1 / 2 : ℝ≥0) < ‖ContinuousLinearMap.id ℝ E‖₊⁻¹
    rw [ContinuousLinearMap.nnnorm_id, inv_one]
    norm_num
  let Φ := ha.toHomeomorph _ hc
  refine ⟨Φ.symm, ?_, Φ.symm_apply_apply, Φ.apply_symm_apply⟩
  have hunit (x : E) : ‖-fderiv ℝ V x‖ < 1 := by
    rw [norm_neg]
    exact (hsmall x).trans_lt (by norm_num)
  let A (x : E) := ContinuousLinearEquiv.ofUnit (Units.oneSub _ (hunit x))
  apply Φ.contDiff_symm (f₀' := A) _ (contDiff_id.add hV)
  intro x
  change HasFDerivAt (fun z ↦ z + V z) (1 - -fderiv ℝ V x) x
  rw [sub_neg_eq_add]
  exact (hasFDerivAt_id x).fun_add (hd x).hasFDerivAt

end GPAM
