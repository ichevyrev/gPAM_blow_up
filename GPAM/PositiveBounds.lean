module

public import GPAM.ReconstructionStep
public import GPAM.Subdivide

/-!
# Positive-degree bounds from lower symbols

The field at each cutoff has an order-one estimate with a possibly
divergent constant. This is automatic from bounded derivatives and zero
diagonal, by `diagonal_bound_of_fderiv`. The output estimates are uniform.
-/

public section

open Real Filter
namespace GPAM.Reconstruction

variable {ι : Type*} {I : Finset ι} {b : ι → ℝ} {a A B : ℝ}
    {G : ℕ → Germ} {c H : ℕ → ι → Germ}

/-- The centered estimate of order `a` and convergence in exactly that
order. Positivity is used only when choosing the subdivision ratio. -/
theorem positive_bounds (ha : 0 < a) (hb : ∀ i ∈ I, b i < a)
    (h₁ : ∀ n, ∃ D : ℝ, 0 ≤ D ∧ CenteredBound (G n) 1 D)
    (h : ∀ n, Reexpands I (G n) (c n) (H n))
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hc : ∀ n, CoefficientBound I b (c n) a A)
    (hH : ∀ n, ∀ i ∈ I, CenteredBound (H n i) (b i) B)
    (hcc : ∀ ε : ℝ, 0 < ε → ∃ J : ℕ, ∀ m ≥ J, ∀ n ≥ J,
      CoefficientBound I b (c n - c m) a ε)
    (hHC : ∀ i ∈ I, CenteredCauchy (fun n ↦ H n i) (b i)) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ n, CenteredBound (G n) a C) ∧ CenteredCauchy G a := by
  obtain ⟨K,hK,hs⟩ : ∃ K : ℝ, 0 < K ∧ Splits K := subdivide
  obtain ⟨L,h₂,hp,hl⟩ := exists_ratio K ha
  have hL : 1 ≤ L := by omega
  have hL' : 1 ≤ (L:ℝ) := by exact_mod_cast hL
  have hn := mul_nonneg (mul_nonneg hA hB) (scaleFactor_nonneg I b a hL')
  constructor
  · refine ⟨18 * K * (A * B * scaleFactor I b a L), mul_nonneg (by positivity) hn, ?_⟩
    intro n
    obtain ⟨D,hD,hb'⟩ := h₁ n
    exact hs.estimate hK hL hp hl hn ((h n).coherent hb hL' hA (hc n) (hH n)) hD hb'
  intro ε hε
  have hη : 0 < ε / (18 * K) := by positivity
  obtain ⟨J,hJ⟩ := coherent_cauchy h hb hA hB hc hH hcc hHC hL' hη
  refine ⟨J, fun m hm n hn' => ?_⟩
  obtain ⟨D,hD,hd⟩ := h₁ n
  obtain ⟨E,hE,he⟩ := h₁ m
  have ht := hs.estimate hK hL hp hl hη.le (hJ m hm n hn') (add_nonneg hD hE) (hd.sub he)
  rwa [mul_div_cancel₀ _ (by positivity : 18 * K ≠ 0)] at ht

end GPAM.Reconstruction
