module

public import GPAM.Inverse
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Bounded derivatives of the inverse and the state coefficient

Write `ψ` for the inverse of `x ↦ x + V x`. Differentiating the inverse identity gives
`T + S ∘L T = id`, with `T = Dψ` and `S = DV ∘ ψ`. In the Leibniz rule at order `n` the
only term containing `DⁿT` on the right has coefficient of norm at most one half.
All other terms use derivatives of `ψ` of order at most `n`.
-/

public section

open scoped ContDiff

namespace GPAM

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem common_bound {f : E → F} (s : Finset ℕ)
    (h : ∀ i ∈ s, ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ i f x‖ ≤ C) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ i ∈ s, ∀ x, ‖iteratedFDeriv ℝ i f x‖ ≤ C := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, le_rfl, by simp⟩
  | @insert i s _ ih =>
    obtain ⟨A, hA⟩ := h i (Finset.mem_insert_self _ _)
    obtain ⟨B, hB, hB'⟩ := ih (fun j hj ↦ h j (Finset.mem_insert_of_mem hj))
    refine ⟨max A B, hB.trans (le_max_right _ _), ?_⟩
    intro j hj x
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact (hA x).trans (le_max_left _ _)
    · exact (hB' j hj x).trans (le_max_right _ _)

/-- Bounds for the positive-order derivatives of the inner map suffice here.
In particular no bound on the inverse itself is needed. -/
theorem bounded_iteratedFDeriv_comp {f : E → E} {g : E → F} (n : ℕ)
    (hg : ContDiff ℝ ∞ g) (hf : ContDiff ℝ ∞ f)
    (hgb : ∀ i : ℕ, i ≤ n → ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ i g x‖ ≤ C)
    (hfb : ∀ i : ℕ, 1 ≤ i → i ≤ n → ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ i f x‖ ≤ C) :
    ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ n (g ∘ f) x‖ ≤ C := by
  obtain ⟨C, _, hC⟩ := common_bound (f := g) (Finset.Iic n)
    (fun i hi ↦ hgb i (Finset.mem_Iic.mp hi))
  obtain ⟨D, hD, hD'⟩ := common_bound (f := f) (Finset.Icc 1 n)
    (fun i hi ↦ hfb i (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2)
  refine ⟨n.factorial * C * D ^ n, fun x ↦ ?_⟩
  apply norm_iteratedFDeriv_comp_le hg hf (by simp)
  · exact fun i hi ↦ hC i (Finset.mem_Iic.mpr hi) _
  · intro i hi hin
    exact (hD' i (Finset.mem_Icc.mpr ⟨hi, hin⟩) x).trans (le_self_pow₀ hD (by omega))

variable {S T : E → E →L[ℝ] E}

/-- Separate the term with all derivatives on the second factor. -/
private theorem leibniz_remainder_bound (n : ℕ) (hS : ContDiff ℝ ∞ S)
    (hT : ContDiff ℝ ∞ T) (hsmall : ∀ x, ‖S x‖ ≤ 1 / 2)
    (hSb : ∀ i : ℕ, i ≤ n → ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ i S x‖ ≤ C)
    (hTb : ∀ i : ℕ, i < n → ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ i T x‖ ≤ C) :
    ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ n (fun y ↦ (S y).comp (T y)) x‖ ≤
      C + 1 / 2 * ‖iteratedFDeriv ℝ n T x‖ := by
  obtain ⟨A, hA, hA'⟩ := common_bound (f := S) (Finset.Iic n)
    (fun i hi ↦ hSb i (Finset.mem_Iic.mp hi))
  obtain ⟨B, _, hB⟩ := common_bound (f := T) (Finset.range n)
    (fun i hi ↦ hTb i (Finset.mem_range.mp hi))
  refine ⟨∑ i ∈ Finset.range n, (n.choose (i + 1) : ℝ) * A * B, fun x ↦ ?_⟩
  refine ((ContinuousLinearMap.compL ℝ E E E).norm_iteratedFDeriv_le_of_bilinear_of_le_one
    hS hT x (n := n) (by simp) (ContinuousLinearMap.norm_compL_le ..)).trans ?_
  rw [Finset.sum_range_succ']
  apply add_le_add
  · apply Finset.sum_le_sum
    intro i hi
    have hin := Finset.mem_range.mp hi
    have h₁ := hA' (i + 1) (Finset.mem_Iic.mpr hin) x
    have h₂ := hB (n - (i + 1)) (Finset.mem_range.mpr (by omega)) x
    have ha : 0 ≤ A := zero_le_one.trans hA
    gcongr
  · rw [Nat.choose_zero_right, Nat.cast_one, one_mul, norm_iteratedFDeriv_zero, Nat.sub_zero]
    exact mul_le_mul_of_nonneg_right (hsmall x) (norm_nonneg _)

private theorem bounded_of_linear_identity (n : ℕ) (hS : ContDiff ℝ ∞ S)
    (hT : ContDiff ℝ ∞ T) (hsmall : ∀ x, ‖S x‖ ≤ 1 / 2)
    (hST : ∀ x, T x + (S x).comp (T x) = ContinuousLinearMap.id ℝ E)
    (hSb : ∀ i : ℕ, i ≤ n → ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ i S x‖ ≤ C)
    (hTb : ∀ i : ℕ, i < n → ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ i T x‖ ≤ C) :
    ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ n T x‖ ≤ C := by
  obtain ⟨C, hC⟩ := leibniz_remainder_bound n hS hT hsmall hSb hTb
  let I := ContinuousLinearMap.id ℝ E
  let P (x : E) := (S x).comp (T x)
  have heq : T = (fun _ : E ↦ I) - P := funext fun x ↦ eq_sub_of_add_eq (hST x)
  have hP : ContDiff ℝ n P := contDiff_infty.mp (hS.clm_comp hT) n
  refine ⟨2 * (‖I‖ + C), fun x ↦ ?_⟩
  have hc : ‖iteratedFDeriv ℝ n (fun _ : E ↦ I) x‖ ≤ ‖I‖ := by
    cases n with
    | zero => rw [norm_iteratedFDeriv_zero]
    | succ k => simp [iteratedFDeriv_succ_const]
  have h : ‖iteratedFDeriv ℝ n T x‖ ≤ ‖I‖ + (C + 1 / 2 * ‖iteratedFDeriv ℝ n T x‖) := by
    conv_lhs => rw [heq, iteratedFDeriv_sub_apply contDiffAt_const hP.contDiffAt]
    exact (norm_sub_le ..).trans (add_le_add hc (hC x))
  linarith only [h]

variable {V ψ : E → E}

private theorem inverse_derivative_identity (hV : ContDiff ℝ ∞ V)
    (hψ : ContDiff ℝ ∞ ψ) (hr : ∀ y, ψ y + V (ψ y) = y) (x : E) :
    fderiv ℝ ψ x + (fderiv ℝ V (ψ x)).comp (fderiv ℝ ψ x) = ContinuousLinearMap.id ℝ E := by
  have hd := (hψ.differentiable (by simp) x).hasFDerivAt
  have hd' := (hV.differentiable (by simp) (ψ x)).hasFDerivAt
  have heq : ψ + V ∘ ψ = id := funext hr
  have h := hd.add (hd'.comp x hd)
  rw [heq] at h
  exact h.unique (hasFDerivAt_id x)

/-- Every positive-order derivative of the inverse is uniformly bounded, provided
the positive-order derivatives of the perturbation are uniformly bounded. -/
theorem bounded_iteratedFDeriv_inverse_add (hV : ContDiff ℝ ∞ V)
    (hsmall : ∀ x, ‖fderiv ℝ V x‖ ≤ 1 / 2)
    (hVb : ∀ n : ℕ, 1 ≤ n → ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ n V x‖ ≤ C)
    (hψ : ContDiff ℝ ∞ ψ) (hr : ∀ y, ψ y + V (ψ y) = y) :
    ∀ n : ℕ, 1 ≤ n → ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ n ψ x‖ ≤ C := by
  have hdV : ContDiff ℝ ∞ (fderiv ℝ V) := hV.fderiv_right (by simp)
  have hdψ : ContDiff ℝ ∞ (fderiv ℝ ψ) := hψ.fderiv_right (by simp)
  have hT (n : ℕ) : ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ n (fderiv ℝ ψ) x‖ ≤ C := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      apply bounded_of_linear_identity n (hdV.comp hψ) hdψ
        (fun x ↦ hsmall (ψ x)) (inverse_derivative_identity hV hψ hr) _ ih
      intro i hin
      apply bounded_iteratedFDeriv_comp i hdV hψ
      · intro j _
        simpa only [norm_iteratedFDeriv_fderiv] using hVb (j + 1) (by omega)
      · rintro (_ | j) hj hji
        · omega
        simpa only [norm_iteratedFDeriv_fderiv] using ih j (by omega)
  rintro (_ | n) hn
  · omega
  simpa only [norm_iteratedFDeriv_fderiv] using hT n

/-- Construction of the smooth bounded state coefficient in §2.3.
Both `V` and `B` include the radial cutoff. The order-zero bound on `g`
is included in the conclusion. -/
theorem exists_smoothBounded_coeff [CompleteSpace E] {B : E → F}
    (hV : ContDiff ℝ ∞ V) (hsmall : ∀ x, ‖fderiv ℝ V x‖ ≤ 1 / 2)
    (hVb : ∀ n : ℕ, 1 ≤ n → ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ n V x‖ ≤ C)
    (hB : ContDiff ℝ ∞ B) (hBb : ∀ n : ℕ, ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ n B x‖ ≤ C) :
    ∃ g : E → F, ContDiff ℝ ∞ g ∧
      (∀ n : ℕ, ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ n g x‖ ≤ C) ∧ ∀ x, g (x + V x) = B x := by
  obtain ⟨ψ, hψ, hl, hr⟩ := exists_smooth_inverse_add hV hsmall
  have hψb := bounded_iteratedFDeriv_inverse_add hV hsmall hVb hψ hr
  refine ⟨B ∘ ψ, hB.comp hψ, ?_, fun x ↦ congrArg B (hl x)⟩
  exact fun n ↦ bounded_iteratedFDeriv_comp n hB hψ (fun i _ ↦ hBb i)
    (fun i hi _ ↦ hψb i hi)

end GPAM
