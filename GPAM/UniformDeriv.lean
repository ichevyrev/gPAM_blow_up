module

public import GPAM.Multiplier

/-!
# Summing bounds for increment multipliers

A summable majorant for the first time and first two spatial derivatives
gives a common bound for all dyadic truncations. The same majorant selects
one Cauchy cutoff for every family satisfying these estimates.
-/

public section

namespace GPAM.DerivativeBound

variable {Y : ℝ → ℝ → ℝ} {B C : ℝ}

theorem mono (h : DerivativeBound Y B) (hBC : B ≤ C) : DerivativeBound Y C :=
  ⟨h.continuous, h.time, h.space, fun t x ↦ (h.dt t x).trans hBC,
    fun t x ↦ (h.dx t x).trans hBC, fun t x ↦ (h.dxx t x).trans hBC⟩

theorem neg (h : DerivativeBound Y B) : DerivativeBound (fun t x ↦ -Y t x) B := by
  refine ⟨h.continuous.neg, fun x ↦ (h.time x).neg, fun t ↦ (h.space t).neg, ?_, ?_, ?_⟩
  · intro t x
    simpa only [deriv.fun_neg', abs_neg] using h.dt t x
  · intro t x
    simpa only [deriv.fun_neg', abs_neg] using h.dx t x
  · intro t x
    simpa only [deriv.fun_neg', abs_neg] using h.dxx t x

theorem sum {ι : Type*} {s : Finset ι} {u : ι → ℝ → ℝ → ℝ} {a : ι → ℝ}
    (h : ∀ i ∈ s, DerivativeBound (u i) (a i)) :
    DerivativeBound (fun t x ↦ ∑ i ∈ s, u i t x) (∑ i ∈ s, a i) := by
  have hd (t x : ℝ) (i : ι) (hi : i ∈ s) : DifferentiableAt ℝ (u i t) x :=
    (h i hi).space t |>.differentiable (by norm_num) x
  have hx (t : ℝ) : deriv (fun x ↦ ∑ i ∈ s, u i t x) = fun x ↦ ∑ i ∈ s, deriv (u i t) x :=
    funext fun x ↦ deriv_fun_sum (hd t x)
  refine ⟨continuous_finsetSum s (fun i hi ↦ (h i hi).continuous),
    fun x ↦ Differentiable.fun_sum (fun i hi ↦ (h i hi).time x),
    fun t ↦ ContDiff.sum (fun i hi ↦ (h i hi).space t), ?_, ?_, ?_⟩
  · intro t x
    rw [deriv_fun_sum (A := fun i t ↦ u i t x) (fun i hi ↦ (h i hi).time x t)]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦ (h i hi).dt t x)
  · intro t x
    rw [hx]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦ (h i hi).dx t x)
  · intro t x
    rw [hx, deriv_fun_sum (A := fun i ↦ deriv (u i t))
      (fun i hi ↦ (h i hi).space t |>.differentiable_deriv_two x)]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦ (h i hi).dxx t x)

variable {u : ℕ → ℝ → ℝ → ℝ} {a : ℕ → ℝ} {ε : ℝ}

/-- The bound depends only on the majorant. -/
theorem truncation_bounds_uniform (ha : Summable a) :
    ∃ B : ℝ, 0 < B ∧ ∀ {u : ℕ → ℝ → ℝ → ℝ},
      (∀ j, 2 ≤ j → DerivativeBound (u j) (a j)) → ∀ N : ℕ,
      DerivativeBound (fun t x ↦ ∑ j ∈ Finset.Icc 2 N, u j t x) B := by
  refine ⟨1 + ∑' j, |a j|, add_pos_of_pos_of_nonneg zero_lt_one
    (tsum_nonneg fun j ↦ abs_nonneg (a j)), ?_⟩
  intro u h N
  refine (sum (u := u) (a := a) (fun j hj ↦ h j (Finset.mem_Icc.mp hj).1)).mono ?_
  exact (Finset.sum_le_sum (fun j _ ↦ le_abs_self (a j))).trans
    ((ha.abs.sum_le_tsum _ (fun j _ ↦ abs_nonneg _)).trans (le_add_of_nonneg_left zero_le_one))

/-- A common cutoff also works for families depending on other parameters. -/
theorem truncation_cauchy_uniform (ha : Summable a) (hε : 0 < ε) :
    ∃ J : ℕ, ∀ {u : ℕ → ℝ → ℝ → ℝ},
      (∀ j, 2 ≤ j → DerivativeBound (u j) (a j)) → ∀ n ≥ J, ∀ m ≥ J,
      DerivativeBound (fun t x ↦ (∑ j ∈ Finset.Icc 2 n, u j t x) -
        ∑ j ∈ Finset.Icc 2 m, u j t x) ε := by
  obtain ⟨S, hS⟩ := summable_iff_vanishing_norm.mp ha ε hε
  refine ⟨S.sup id, ?_⟩
  intro u h
  have htail {m n : ℕ} (hm : S.sup id ≤ m) (hmn : m ≤ n) :
      DerivativeBound (fun t x ↦ (∑ j ∈ Finset.Icc 2 n, u j t x) -
        ∑ j ∈ Finset.Icc 2 m, u j t x) ε := by
    let R := Finset.Icc 2 n \ Finset.Icc 2 m
    have hj : ∀ j ∈ R, 2 ≤ j := fun _ h ↦ (Finset.mem_Icc.mp (Finset.mem_sdiff.mp h).1).1
    have hd : Disjoint R S := by
      refine Finset.disjoint_left.mpr fun j hr hs ↦ (Finset.mem_sdiff.mp hr).2 ?_
      exact Finset.mem_Icc.mpr ⟨hj j hr, (Finset.le_sup (f := id) hs).trans hm⟩
    simp_rw [← Finset.sum_sdiff_eq_sub (Finset.Icc_subset_Icc le_rfl hmn)]
    exact (sum (u := u) (a := a) (fun j h' ↦ h j (hj j h'))).mono
      ((le_abs_self _).trans (hS R hd).le)
  intro n hn m hm
  rcases le_total m n with hmn | hnm
  · exact htail hm hmn
  · simpa only [neg_sub] using (htail hn hnm).neg

end GPAM.DerivativeBound
