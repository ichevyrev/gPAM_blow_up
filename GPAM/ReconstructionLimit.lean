module

public import GPAM.Distribution
public import GPAM.BoxExpansion
public import GPAM.PositiveBounds

/-!
# From estimates at the center to convergence of distributions

Decompose a general compact test at one fixed resolution that makes the
subtests small. The increment between the original base point and each
subtest center is a linear combination of lower columns.
-/

@[expose] public section
noncomputable section

open Real Filter Set Topology

namespace GPAM.Reconstruction

variable {a A B C R s y : ℝ} {L : ℕ}

private theorem large_test {G : Germ} (hs : Splits A) (hA : 0 < A) (hL : 1 ≤ L)
    (hR : 0 < R) (hd : R / (L:ℝ) ≤ 1) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (h : CenteredBound G a B) (he : BoxBound G s y R (R/L) C)
    {φ : ℝ → ℝ → ℝ} (hφ : UnitTest φ) :
    |testPair (G s y) φ R 0 0| ≤ 9 * A * (C + B * (R / (L:ℝ))^a) := by
  obtain ⟨m,u,v,ψ,hm,hu,eq⟩ := hs L hL φ hφ R hR 0 0
  have hL' : (0:ℝ) < L := by exact_mod_cast hL
  have hδ := div_pos hR hL'
  rw [eq _ (h.continuous _ _)]
  apply abs_subdivision hA hL' hm (by positivity)
  intro i hi
  obtain ⟨ht,hx,hψ⟩ := hu i hi
  simp only [sub_zero] at ht hx
  have ht' := he _ _ ht hx _ hψ
  rw [testPair_sub (h.continuous _ _) (h.continuous _ _) hψ hδ] at ht'
  refine le_trans ?_ (add_le_add ht' (h.bound _ hψ _ hδ hd (u i) (v i)))
  simpa only [sub_zero] using abs_sub_le
    (testPair (G s y) (ψ i) (R / L) (u i) (v i))
    (testPair (G (u i) (v i)) (ψ i) (R / L) (u i) (v i)) 0

/-- Boundedness and convergence of the off-center terms on every
fixed rectangle. Here the scale is fixed and need not tend to zero. -/
def BoxControl (G : ℕ → Germ) : Prop :=
  ∀ s y R, 1 ≤ R → ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
    (∃ C : ℝ, 0 ≤ C ∧ ∀ n, BoxBound (G n) s y R δ C) ∧
    (∀ ε : ℝ, 0 < ε → ∃ J : ℕ, ∀ m ≥ J, ∀ n ≥ J, BoxBound (G n - G m) s y R δ ε)

variable {G : ℕ → Germ}

private theorem BoxControl.large (he : BoxControl G) (hB : 0 ≤ B)
    (h : ∀ n, CenteredBound (G n) a B) (hC : CenteredCauchy G a)
    (s y R : ℝ) (hR : 1 ≤ R) :
    (∃ D : ℝ, ∀ n, ∀ φ : ℝ → ℝ → ℝ, UnitTest φ → |testPair (G n s y) φ R 0 0| ≤ D) ∧
    ∀ φ : ℝ → ℝ → ℝ, UnitTest φ → CauchySeq (fun n => testPair (G n s y) φ R 0 0) := by
  obtain ⟨K,hK,hs⟩ : ∃ K : ℝ, 0 < K ∧ Splits K := subdivide
  obtain ⟨L,hL⟩ := exists_nat_gt R
  have hL' : 1 ≤ L := by exact_mod_cast hR.trans hL.le
  have hR' := zero_lt_one.trans_le hR
  have hδ := div_pos hR' (hR'.trans hL)
  have hd := (div_le_one (hR'.trans hL)).mpr hL.le
  obtain ⟨⟨C,hc,hb⟩,ht⟩ := he s y R hR _ hδ hd
  refine ⟨⟨_, fun n _ hφ => large_test hs hK hL' hR' hd hB hc (h n) (hb n) hφ⟩, ?_⟩
  intro φ hφ
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  let η := ε / 2 / (9 * K * (1 + (R / (L:ℝ))^a))
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨J,hJ⟩ := hC η hη
  obtain ⟨J',hJ'⟩ := ht η hη
  refine ⟨max J J', ?_⟩
  intro m hm n hn
  obtain ⟨hm₁,hm₂⟩ := max_le_iff.mp hm
  obtain ⟨hn₁,hn₂⟩ := max_le_iff.mp hn
  rw [Real.dist_eq, ← testPair_sub ((h m).continuous _ _) ((h n).continuous _ _) hφ hR']
  refine (large_test hs hK hL' hR' hd hη.le hη.le
    (hJ n hn₁ m hm₁) (hJ' n hn₂ m hm₂) hφ).trans_lt ?_
  calc
    _ = η * (9 * K * (1 + (R / (L:ℝ))^a)) := by ring
    _ = ε / 2 := div_mul_cancel₀ _ (by positivity)
    _ < ε := half_lt_self hε

/-- Realise the limit of each column in Mathlib's space of distributions. -/
def columnLimit (G : ℕ → Germ) (s y : ℝ) : PlaneDistribution :=
  limUnder atTop (fun n => inducedDistribution (G n s y))

theorem BoxControl.tendsto (he : BoxControl G) (hB : 0 ≤ B)
    (h : ∀ n, CenteredBound (G n) a B) (hC : CenteredCauchy G a) (s y : ℝ) :
    Tendsto (fun n => inducedDistribution (G n s y)) atTop (𝓝 (columnLimit G s y)) := by
  apply tendsto_nhds_limUnder
  apply distributional_limit
  · intro φ
    by_cases hφ : φ = 0
    · exact ⟨0, by simp [hφ]⟩
    obtain ⟨R,hR,hr⟩ := φ.exists_radius
    obtain ⟨c,hc⟩ := cauchySeq_tendsto_of_complete
      ((he.large hB h hC s y R hR).2 _ (PlaneTest.unit_normalized hφ hR hr))
    exact ⟨_, (hc.const_mul (R^5 * φ.size)).congr fun n =>
      (PlaneTest.induced_normalized ((h n).continuous s y) hφ hR).symm⟩
  intro R hR
  obtain ⟨D,hD⟩ := (he.large hB h hC s y R hR).1
  refine ⟨R^5 * D, ?_⟩
  intro φ hφ n
  by_cases hz : φ = 0
  · simp [hz]
  have hR' := zero_lt_one.trans_le hR
  have hp := PlaneTest.size_pos hz
  rw [PlaneTest.induced_normalized ((h n).continuous s y) hz hR, Real.norm_eq_abs,
    abs_mul, abs_of_pos (show 0 < R^5 * φ.size by positivity), mul_right_comm (R^5) D]
  exact mul_le_mul_of_nonneg_left (hD n _ (PlaneTest.unit_normalized hz hR hφ)) (by positivity)

end GPAM.Reconstruction
