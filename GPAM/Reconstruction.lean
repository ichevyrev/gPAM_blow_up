module

public import GPAM.ReconstructionLimit
public import GPAM.DiagonalExtension
public import GPAM.Seed

/-!
# Reconstruction of one positive column

A column for a smooth cutoff vanishes on the diagonal. Its re-expansion
uses finitely many already constructed columns. The conclusion includes
convergence as distributions and in the uniform model testing estimate.
-/

@[expose] public section
noncomputable section

open Real Filter Topology
namespace GPAM.Reconstruction

variable {ι : Type*} {I : Finset ι} {b : ι → ℝ} {a A B : ℝ}
    {G : ℕ → Germ} {c H : ℕ → ι → Germ}

/-- The smooth realizations converge as distributions at every base point.
All estimates on normalized tests are uniform over base points. -/
structure ColumnConverges (G : ℕ → Germ) (a : ℝ) : Prop where
  bounded : ∃ C : ℝ, 0 ≤ C ∧ ∀ n, CenteredBound (G n) a C
  cauchy : CenteredCauchy G a
  distributions : ∀ s y, Tendsto (fun n => inducedDistribution (G n s y))
    atTop (𝓝 (columnLimit G s y))

theorem ColumnConverges.testing (h : ColumnConverges G a) :
    ∃ C : ℝ, 0 ≤ C ∧ Negative.Tested (fun z => columnLimit G z.1 z.2) a C := by
  obtain ⟨C,hC,hb⟩ := h.bounded
  refine ⟨C,hC,fun φ hφ δ hδ hd z => ?_⟩
  have he : Continuous (fun d : PlaneDistribution => d (φ.rescaled hφ hδ z.1 z.2)) :=
    continuous_eval_const _
  apply le_of_tendsto ((he.tendsto _).comp (h.distributions z.1 z.2)).abs
  exact Eventually.of_forall fun n => Negative.tested_of_bound (hb n) φ hφ δ hδ hd z

theorem ColumnConverges.testing_error (h : ColumnConverges G a) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, Negative.Tested (fun z => inducedDistribution (G n z.1 z.2) -
      columnLimit G z.1 z.2) a ε := by
  obtain ⟨J,hJ⟩ := h.cauchy ε hε
  obtain ⟨_,_,hb⟩ := h.bounded
  filter_upwards [eventually_ge_atTop J] with n hn φ hφ δ hδ hd z
  have he : Continuous (fun d : PlaneDistribution => d (φ.rescaled hφ hδ z.1 z.2)) :=
    continuous_eval_const _
  apply le_of_tendsto ((he.tendsto _).comp (tendsto_const_nhds.sub
    (h.distributions z.1 z.2))).abs
  filter_upwards [eventually_ge_atTop J] with m hm
  simp only [Function.comp_apply]
  rw [← inducedDistribution_sub ((hb n).continuous z.1 z.2) ((hb m).continuous z.1 z.2)]
  exact Negative.tested_of_bound (hJ m hm n hn) φ hφ δ hδ hd z

/-- An inductive step in which the initial order-one constants can
depend on the smooth cutoff. No rate of convergence is required. -/
theorem positive_column (ha : 0 < a) (hb : ∀ i ∈ I, b i < a)
    (h₁ : ∀ n, ∃ D : ℝ, 0 ≤ D ∧ CenteredBound (G n) 1 D)
    (h : ∀ n s y u v, G n s y - G n u v = expansion I (c n) (H n) s y u v)
    (hH : ∀ i ∈ I, ColumnConverges (fun n => H n i) (b i))
    (hc : ∃ A : ℝ, 0 ≤ A ∧ ∀ n, CoefficientBound I b (c n) a A)
    (hcc : ∀ ε : ℝ, 0 < ε → ∃ J : ℕ, ∀ m ≥ J, ∀ n ≥ J,
      CoefficientBound I b (c n - c m) a ε)
    (hx : ∀ s y R, 1 ≤ R → ∃ A : ℝ, 0 ≤ A ∧ ∀ n, BoxCoefficientBound I (c n) s y R A)
    (hxc : ∀ s y R, 1 ≤ R → ∀ ε : ℝ, 0 < ε → ∃ J : ℕ, ∀ m ≥ J, ∀ n ≥ J,
      BoxCoefficientBound I (c n - c m) s y R ε) :
    ColumnConverges G a := by
  obtain ⟨A,hA,hc⟩ := hc
  have hB : ∀ᶠ B : ℝ in atTop, 0 ≤ B ∧ ∀ i ∈ I, ∀ n, CenteredBound (H n i) (b i) B := by
    refine (eventually_ge_atTop 0).and ((Finset.eventually_all I).mpr ?_)
    intro i hi
    obtain ⟨C,_,hb⟩ := (hH i hi).bounded
    filter_upwards [eventually_ge_atTop C] with B hB n
    exact (hb n).mono hB
  obtain ⟨B,hB,hH'⟩ := hB.exists
  have he : ∀ n, Reexpands I (G n) (c n) (H n) := fun n s y u v _ => h n s y u v
  have hu : ∀ n, ∀ i ∈ I, CenteredBound (H n i) (b i) B := fun n i hi => hH' i hi n
  have hv : ∀ i ∈ I, CenteredCauchy (fun n => H n i) (b i) := fun i hi => (hH i hi).cauchy
  obtain ⟨⟨D,hD,hd⟩,ht⟩ := positive_bounds ha hb h₁ he hA hB hc hu hcc hv
  have hbox : BoxControl G := box_expansion h hB hu hv hx hxc
  exact ⟨⟨D,hD,hd⟩,ht,hbox.tendsto hD hd ht⟩

end GPAM.Reconstruction
