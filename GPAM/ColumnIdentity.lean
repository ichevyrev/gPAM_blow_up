module

public import GPAM.Reconstruction

/-!
# Consistency of the limiting column

The pointwise re-expansion identities at smooth cutoffs are finite sums
of scalar multiples of lower fields. Passing to the limit requires only
pointwise convergence of the coefficients at each pair of base points.
-/

public section
noncomputable section

open Filter Topology

namespace GPAM.Reconstruction

variable {ι : Type*} {I : Finset ι}

/-- The distribution induced by a finite re-expansion is the corresponding
linear combination of induced distributions. -/
theorem induced_expansion (c H : ι → Germ) (s y u v : ℝ)
    (hH : ∀ i ∈ I, Continuous (H i u v).uncurry) :
    inducedDistribution (expansion I c H s y u v) =
      ∑ i ∈ I, c i u v s y • inducedDistribution (H i u v) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    have he : expansion ∅ c H s y u v = (0 : ℝ) • (0 : ℝ → ℝ → ℝ) := by
      funext t x
      simp [expansion]
    rw [he, inducedDistribution_smul, zero_smul, Finset.sum_empty]
  | @insert i J hi ih =>
    have hJ : ∀ j ∈ J, Continuous (H j u v).uncurry :=
      fun j hj => hH j (Finset.mem_insert_of_mem hj)
    have h₁ : Continuous (c i u v s y • H i u v).uncurry :=
      (hH i (Finset.mem_insert_self ..)).const_smul (c i u v s y)
    have h₂ : Continuous (expansion J c H s y u v).uncurry :=
      continuous_finsetSum J fun j hj => continuous_const.mul (hJ j hj)
    have he : expansion (insert i J) c H s y u v =
        c i u v s y • H i u v + expansion J c H s y u v := by
      funext t x
      simp only [expansion, Finset.sum_insert hi, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [he, inducedDistribution_add h₁ h₂, inducedDistribution_smul, ih hJ, Finset.sum_insert hi]

variable {G : ℕ → Germ} {c H : ℕ → ι → Germ} {c₀ : ι → Germ} {a : ℝ} {b : ι → ℝ}

/-- The limiting re-expansion holds as an equality of distributions on
the full space-time cover. -/
theorem ColumnConverges.consistent (hg : ColumnConverges G a)
    (hH : ∀ i ∈ I, ColumnConverges (fun n => H n i) (b i))
    (h : ∀ n s y u v, G n s y - G n u v = expansion I (c n) (H n) s y u v)
    (hc : ∀ i ∈ I, ∀ u v s y, Tendsto (fun n => c n i u v s y) atTop (𝓝 (c₀ i u v s y)))
    (s y u v : ℝ) :
    columnLimit G s y - columnLimit G u v =
      ∑ i ∈ I, c₀ i u v s y • columnLimit (fun n => H n i) u v := by
  obtain ⟨_,_,hb⟩ := hg.bounded
  have he (n : ℕ) : inducedDistribution (G n s y) - inducedDistribution (G n u v) =
      ∑ i ∈ I, c n i u v s y • inducedDistribution (H n i u v) := by
    rw [← inducedDistribution_sub ((hb n).continuous s y) ((hb n).continuous u v), h]
    refine induced_expansion _ _ _ _ _ _ fun i hi => ?_
    obtain ⟨_,_,hB⟩ := (hH i hi).bounded
    exact (hB n).continuous u v
  apply tendsto_nhds_unique (((hg.distributions s y).sub (hg.distributions u v)).congr he)
  exact tendsto_finsetSum I fun i hi =>
    (hc i hi u v s y).smul ((hH i hi).distributions u v)

end GPAM.Reconstruction
