module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.Normed.Group.InfiniteSum

/-!
# Dyadic summation for the integration estimate

For the integration estimate in Remark 4.4 we use scales `ℓ = 2⁻ʲ` and split the
Taylor remainder at the distance `d`. The finite-sum estimates below allow
arbitrary subsets of the scales. In particular all constants are independent
of a truncation and of `d`.

`PerScale` states the analytic input explicitly. The convolution at the
evaluation point is `u j`, its Taylor coefficients at the base point are
`J i j`, and the corresponding monomials are `X i`. The inputs are bounds
for these monomials and coefficients, a Taylor remainder estimate at the
coarse scales, and the re-expansion estimate at the fine scales.
`PerScale.tsum_remainder` sums them in any real Banach space.
-/

@[expose] public section
noncomputable section

open Real

namespace GPAM.IntegrationBounds

/-- The dyadic length of level `j`. -/
def scale (j : ℕ) : ℝ := ((2 : ℝ)⁻¹) ^ j

/-- Sum of the geometric majorant with positive exponent `s`. -/
def geom (s : ℝ) : ℝ := (1 - ((2 : ℝ)⁻¹) ^ s)⁻¹

variable {s d : ℝ} {S : Finset ℕ}

theorem scale_pos (j : ℕ) : 0 < scale j := by unfold scale; positivity

theorem geom_pos (hs : 0 < s) : 0 < geom s :=
  inv_pos.mpr (sub_pos.mpr (rpow_lt_one (by norm_num) (by norm_num) hs))

private theorem sum_geometric_image (hs : 0 < s) (f : ℕ → ℕ)
    (hf : Set.InjOn f (↑S : Set ℕ)) :
    ∑ j ∈ S, scale (f j) ^ s ≤ geom s := by
  have hp := rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2⁻¹) s
  have hq := rpow_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num) hs
  have h := (summable_geometric_of_lt_one hp.le hq).sum_le_tsum (S.image f)
    (fun j _ ↦ pow_nonneg hp.le j)
  rw [Finset.sum_image hf, tsum_geometric_of_lt_one hp.le hq] at h
  simpa only [scale, geom, rpow_pow_comm (by norm_num : (0 : ℝ) ≤ 2⁻¹)] using h

/-- Fine scales are dominated by the largest length when the exponent is positive. -/
theorem sum_fine (hs : 0 < s) (hd : 0 < d) (hS : ∀ j ∈ S, scale j ≤ d) :
    ∑ j ∈ S, scale j ^ s ≤ geom s * d ^ s := by
  rcases S.eq_empty_or_nonempty with h | h
  · rw [h, Finset.sum_empty]
    exact mul_nonneg (geom_pos hs).le (rpow_nonneg hd.le _)
  let m := S.min' h
  have hm (j : ℕ) (hj : j ∈ S) : m ≤ j := S.min'_le j hj
  have hi : Set.InjOn (fun j ↦ j - m) (↑S : Set ℕ) := by
    intro i hi j hj he
    have := hm i hi
    have := hm j hj
    dsimp only at he
    omega
  have he (j : ℕ) (hj : j ∈ S) : scale j ^ s = scale (j - m) ^ s * scale m ^ s := by
    rw [← mul_rpow (scale_pos _).le (scale_pos _).le, scale, scale, scale,
      ← pow_add, Nat.sub_add_cancel (hm j hj)]
  rw [Finset.sum_congr rfl he, ← Finset.sum_mul]
  exact mul_le_mul (sum_geometric_image hs _ hi)
    (rpow_le_rpow (scale_pos m).le (hS m (S.min'_mem h)) hs.le)
    (rpow_nonneg (scale_pos _).le _) (geom_pos hs).le

/-- Coarse scales are dominated by the smallest length when the exponent is negative. -/
theorem sum_coarse (hs : s < 0) (hd : 0 < d) (hS : ∀ j ∈ S, d ≤ scale j) :
    ∑ j ∈ S, scale j ^ s ≤ geom (-s) * d ^ s := by
  have hs' := neg_pos.mpr hs
  rcases S.eq_empty_or_nonempty with h | h
  · rw [h, Finset.sum_empty]
    exact mul_nonneg (geom_pos hs').le (rpow_nonneg hd.le _)
  let m := S.max' h
  have hm (j : ℕ) (hj : j ∈ S) : j ≤ m := S.le_max' j hj
  have hi : Set.InjOn (fun j ↦ m - j) (↑S : Set ℕ) := by
    intro i hi j hj he
    have := hm i hi
    have := hm j hj
    dsimp only at he
    omega
  have he (j : ℕ) (hj : j ∈ S) : scale j ^ s = scale (m - j) ^ (-s) * scale m ^ s := by
    have hm' : scale m = scale (m - j) * scale j := by
      rw [scale, scale, scale, ← pow_add, Nat.sub_add_cancel (hm j hj)]
    rw [hm', mul_rpow (scale_pos _).le (scale_pos _).le, rpow_neg (scale_pos _).le,
      inv_mul_cancel_left₀ (rpow_pos_of_pos (scale_pos _) _).ne']
  rw [Finset.sum_congr rfl he, ← Finset.sum_mul]
  exact mul_le_mul (sum_geometric_image hs' _ hi)
    (rpow_le_rpow_of_nonpos hd (hS m (S.max'_mem h)) hs.le)
    (rpow_nonneg (scale_pos _).le _) (geom_pos hs').le

variable {E : Type*} [NormedAddCommGroup E] {a D C : ℝ}

/-- Every Taylor coefficient of order below the integration degree is
absolutely summable at the base point. -/
theorem taylor_coefficient {k : ℕ} (hk : (k : ℝ) < D) (hC : 0 ≤ C)
    {u : ℕ → E} (hu : ∀ j, ‖u j‖ ≤ C * scale j ^ (D - k)) :
    Summable (fun j ↦ ‖u j‖) ∧ ∑' j, ‖u j‖ ≤ C * geom (D - k) := by
  have h (S : Finset ℕ) : ∑ j ∈ S, ‖u j‖ ≤ C * geom (D - k) := by
    apply (Finset.sum_le_sum (fun j _ ↦ hu j)).trans
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ hC
    have hs := sum_fine (S := S) (sub_pos.mpr hk) zero_lt_one
      (fun j _ ↦ pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num) (n := j))
    simpa only [one_rpow, mul_one] using hs
  have hsum := summable_of_sum_le (fun j ↦ norm_nonneg (u j)) h
  exact ⟨hsum, hsum.tsum_le_of_sum_le h⟩

/-- Coarse-scale derivative estimate at any order strictly above the
integration degree. In the noninteger grading one can take `k = ⌈D⌉₊`. -/
theorem coarse_derivative {k : ℕ} (hk : D < (k : ℝ)) (hC : 0 ≤ C)
    (hd : 0 < d) (hS : ∀ j ∈ S, d ≤ scale j)
    {u : ℕ → E} (hu : ∀ j ∈ S, ‖u j‖ ≤ C * scale j ^ (D - k)) :
    ∑ j ∈ S, ‖u j‖ ≤ C * geom ((k : ℝ) - D) * d ^ (D - k) := by
  apply (Finset.sum_le_sum hu).trans
  rw [← Finset.mul_sum, mul_assoc C, ← neg_sub D]
  exact mul_le_mul_of_nonneg_left (sum_coarse (sub_neg.mpr hk) hd hS) hC

/-- Taylor's remainder at the coarse scales gains the full power of `d`. -/
theorem coarse_remainder {m : ℕ} (hm : D < (m : ℝ)) (hC : 0 ≤ C)
    (hd : 0 < d) (hS : ∀ j ∈ S, d ≤ scale j)
    {u : ℕ → E} (hu : ∀ j ∈ S, ‖u j‖ ≤ C * d ^ m * scale j ^ (D - m)) :
    ∑ j ∈ S, ‖u j‖ ≤ C * geom ((m : ℝ) - D) * d ^ D := by
  have h := coarse_derivative hm (mul_nonneg hC (pow_nonneg hd.le m)) hd hS hu
  apply h.trans_eq
  rw [← rpow_natCast, rpow_sub hd]
  field_simp

private theorem fine_weighted {t : ℝ} (hs : 0 < s) (hC : 0 ≤ C)
    (hd : 0 < d) (hS : ∀ j ∈ S, scale j ≤ d) :
    ∑ j ∈ S, C * d ^ t * scale j ^ s ≤ C * geom s * d ^ (t + s) := by
  rw [← Finset.mul_sum, rpow_add hd]
  apply (mul_le_mul_of_nonneg_left (sum_fine hs hd hS)
    (mul_nonneg hC (rpow_nonneg hd.le t))).trans_eq
  ring

/-- Each re-expansion degree contributes the same power `a+2`, since
`b > -2` makes the small-scale geometric series summable. -/
theorem reexpansion_term {b : ℝ} (hb : -2 < b) (hC : 0 ≤ C)
    (hd : 0 < d) (hS : ∀ j ∈ S, scale j ≤ d) :
    ∑ j ∈ S, C * d ^ (a - b) * scale j ^ (b + 2) ≤ C * geom (b + 2) * d ^ (a + 2) := by
  simpa only [show a - b + (b + 2) = a + 2 by ring] using
    fine_weighted (t := a - b) (s := b + 2) (by linarith) hC hd hS

variable {ι κ : Type*} {I : Finset ι} {B : Finset κ} {k : ι → ℕ} {b : κ → ℝ}

/-- Sum of the unexpanded convolution at fine scales, allowing distinct
symbols with the same numerical degree in the finite re-expansion. -/
theorem fine_convolution (hb : ∀ r ∈ B, -2 < b r) (hC : 0 ≤ C)
    (hd : 0 < d) (hS : ∀ j ∈ S, scale j ≤ d)
    {u : ℕ → E} (hu : ∀ j ∈ S, ‖u j‖ ≤
      ∑ r ∈ B, C * d ^ (a - b r) * scale j ^ (b r + 2)) :
    ∑ j ∈ S, ‖u j‖ ≤ C * (∑ r ∈ B, geom (b r + 2)) * d ^ (a + 2) := by
  apply (Finset.sum_le_sum hu).trans
  rw [Finset.sum_comm, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_le_sum fun r hr ↦ reexpansion_term (hb r hr) hC hd hS

variable [NormedSpace ℝ E]

/-- Multiply a group coefficient and a convolution bound at the new base
point, and sum over a finite re-expansion. This supplies the fine-scale
input to `PerScale` from the two model bounds and the consistency identity. -/
theorem fine_of_reexpansion {C₁ C₂ : ℝ} (hC : C₁ * C₂ ≤ C) (hd : 0 ≤ d)
    {j : ℕ} {u : E} {Γ : κ → ℝ} {v : κ → E}
    (he : u = ∑ r ∈ B, Γ r • v r)
    (hΓ : ∀ r ∈ B, |Γ r| ≤ C₁ * d ^ (a - b r))
    (hv : ∀ r ∈ B, ‖v r‖ ≤ C₂ * scale j ^ (b r + 2)) :
    ‖u‖ ≤ ∑ r ∈ B, C * d ^ (a - b r) * scale j ^ (b r + 2) := by
  rw [he]
  apply (norm_sum_le _ _).trans
  refine Finset.sum_le_sum fun r hr ↦ ?_
  rw [norm_smul, Real.norm_eq_abs]
  calc
    _ ≤ (C₁ * d ^ (a - b r)) * (C₂ * scale j ^ (b r + 2)) :=
      mul_le_mul (hΓ r hr) (hv r hr) (norm_nonneg _) ((abs_nonneg _).trans (hΓ r hr))
    _ = C₁ * C₂ * d ^ (a - b r) * scale j ^ (b r + 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC (rpow_nonneg hd _)) (rpow_nonneg (scale_pos j).le _)

/-- Sum of all Taylor terms at fine scales, including their monomials. -/
theorem fine_taylor (hk : ∀ i ∈ I, (k i : ℝ) < D) (hC : 0 ≤ C)
    (hd : 0 < d) (hS : ∀ j ∈ S, scale j ≤ d) {X : ι → ℝ} {J : ι → ℕ → E}
    (hX : ∀ i ∈ I, |X i| ≤ d ^ k i)
    (hJ : ∀ i ∈ I, ∀ j, ‖J i j‖ ≤ C * scale j ^ (D - k i)) :
    ∑ j ∈ S, ‖∑ i ∈ I, X i • J i j‖ ≤
      C * (∑ i ∈ I, geom (D - k i)) * d ^ D := by
  apply (Finset.sum_le_sum (fun j _ ↦ norm_sum_le I (fun i ↦ X i • J i j))).trans
  rw [Finset.sum_comm, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hs := fine_weighted (t := (k i : ℝ)) (sub_pos.mpr (hk i hi)) hC hd hS
  rw [add_sub_cancel, rpow_natCast] at hs
  refine (Finset.sum_le_sum fun j _ ↦ ?_).trans hs
  rw [norm_smul, Real.norm_eq_abs]
  apply (mul_le_mul (hX i hi) (hJ i hi j) (norm_nonneg _) (pow_nonneg hd.le _)).trans_eq
  ring

/-- The first integral order strictly above a noninteger degree. -/
theorem lt_ceil (hD : ∀ n : ℕ, D ≠ (n : ℝ)) : D < (⌈D⌉₊ : ℝ) :=
  lt_of_le_of_ne (Nat.le_ceil _) (hD _)

/-- Sum of the three geometric constants in the Taylor remainder estimate. -/
def remainderConstant (a : ℝ) (m : ℕ) (I : Finset ι) (k : ι → ℕ)
    (B : Finset κ) (b : κ → ℝ) : ℝ :=
  geom ((m : ℝ) - (a + 2)) + ((∑ r ∈ B, geom (b r + 2)) +
    ∑ i ∈ I, geom (a + 2 - k i))

variable {m : ℕ} {u : ℕ → E} {X : ι → ℝ} {J : ι → ℕ → E}

/-- Analytic estimates required at each scale. The index sets can contain
several distinct terms of the same degree. -/
structure PerScale (a d C : ℝ) (m : ℕ) (I : Finset ι) (k : ι → ℕ)
    (B : Finset κ) (b : κ → ℝ) (u : ℕ → E) (X : ι → ℝ) (J : ι → ℕ → E) : Prop where
  monomial : ∀ i ∈ I, |X i| ≤ d ^ k i
  coefficient : ∀ i ∈ I, ∀ j, ‖J i j‖ ≤ C * scale j ^ (a + 2 - k i)
  coarse : ∀ j, d ≤ scale j →
    ‖u j - ∑ i ∈ I, X i • J i j‖ ≤ C * d ^ m * scale j ^ (a + 2 - m)
  fine : ∀ j, scale j < d → ‖u j‖ ≤
    ∑ r ∈ B, C * d ^ (a - b r) * scale j ^ (b r + 2)

/-- Absolute remainder bound for every finite set of scales. -/
theorem PerScale.sum_remainder (h : PerScale a d C m I k B b u X J)
    (hD : 0 < a + 2) (hm : a + 2 < (m : ℝ)) (hk : ∀ i ∈ I, (k i : ℝ) < a + 2)
    (hb : ∀ r ∈ B, -2 < b r) (hC : 0 ≤ C) (hd : 0 ≤ d) (S : Finset ℕ) :
    ∑ j ∈ S, ‖u j - ∑ i ∈ I, X i • J i j‖ ≤
      C * remainderConstant a m I k B b * d ^ (a + 2) := by
  rcases hd.eq_or_lt with he | hd
  · subst d
    have hm' : 0 < m := by exact_mod_cast hD.trans hm
    rw [zero_rpow hD.ne', mul_zero]
    exact Finset.sum_nonpos fun j _ ↦ by
      simpa only [zero_pow hm'.ne', mul_zero, zero_mul] using h.coarse j (scale_pos j).le
  let L := S.filter fun j ↦ d ≤ scale j
  let R := S.filter fun j ↦ ¬d ≤ scale j
  have hl : ∀ j ∈ L, d ≤ scale j := fun _ hj ↦ (Finset.mem_filter.mp hj).2
  have hr : ∀ j ∈ R, scale j < d :=
    fun _ hj ↦ lt_of_not_ge (Finset.mem_filter.mp hj).2
  have hr' : ∀ j ∈ R, scale j ≤ d := fun j hj ↦ (hr j hj).le
  have h₁ := coarse_remainder (u := fun j ↦ u j - ∑ i ∈ I, X i • J i j)
     hm hC hd hl (fun j hj ↦ h.coarse j (hl j hj))
  have h₂ := fine_convolution (u := u) (a := a) hb hC hd hr'
    (fun j hj ↦ h.fine j (hr j hj))
  have h₃ := fine_taylor hk hC hd hr' h.monomial h.coefficient
  have hR : ∑ j ∈ R, ‖u j - ∑ i ∈ I, X i • J i j‖ ≤
      C * (∑ r ∈ B, geom (b r + 2)) * d ^ (a + 2) +
      C * (∑ i ∈ I, geom (a + 2 - k i)) * d ^ (a + 2) := by
    apply (Finset.sum_le_sum fun j _ ↦ norm_sub_le (u j) (∑ i ∈ I, X i • J i j)).trans
    rw [Finset.sum_add_distrib]
    exact add_le_add h₂ h₃
  rw [← Finset.sum_filter_add_sum_filter_not S (fun j ↦ d ≤ scale j)]
  apply (add_le_add h₁ hR).trans_eq
  unfold remainderConstant
  ring

/-- The convolution and jet coefficients converge, and summing the jets before
subtracting them yields a remainder of order `d ^ (a + 2)`. -/
theorem PerScale.tsum_remainder [CompleteSpace E] (h : PerScale a d C m I k B b u X J)
    (hD : 0 < a + 2) (hm : a + 2 < (m : ℝ)) (hk : ∀ i ∈ I, (k i : ℝ) < a + 2)
    (hb : ∀ r ∈ B, -2 < b r) (hC : 0 ≤ C) (hd : 0 ≤ d) :
    (∀ i ∈ I, Summable (fun j ↦ ‖J i j‖)) ∧
    Summable (fun j ↦ ‖u j - ∑ i ∈ I, X i • J i j‖) ∧ Summable u ∧
    ‖(∑' j, u j) - ∑ i ∈ I, X i • (∑' j, J i j)‖ ≤
      C * remainderConstant a m I k B b * d ^ (a + 2) := by
  let R (j : ℕ) := u j - ∑ i ∈ I, X i • J i j
  have hfin := h.sum_remainder hD hm hk hb hC hd
  have hR : Summable (fun j ↦ ‖R j‖) := summable_of_sum_le (fun j ↦ norm_nonneg _) hfin
  have hjet : ∀ i ∈ I, Summable (fun j ↦ ‖J i j‖) :=
    fun i hi ↦ (taylor_coefficient (hk i hi) hC (h.coefficient i hi)).1
  have hP : HasSum (fun j ↦ ∑ i ∈ I, X i • J i j) (∑ i ∈ I, X i • (∑' j, J i j)) :=
    hasSum_sum (fun i hi ↦ (hjet i hi).of_norm.hasSum.const_smul (X i))
  have hu : HasSum u ((∑' j, R j) + ∑ i ∈ I, X i • (∑' j, J i j)) :=
    (hR.of_norm.hasSum.add hP).congr_fun (fun j ↦ (sub_add_cancel _ _).symm)
  refine ⟨hjet, hR, hu.summable, ?_⟩
  rw [hu.tsum_eq, add_sub_cancel_right]
  exact (norm_tsum_le_tsum_norm hR).trans (hR.tsum_le_of_sum_le hfin)

end GPAM.IntegrationBounds
