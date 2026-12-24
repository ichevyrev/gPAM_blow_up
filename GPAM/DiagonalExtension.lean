module

public import GPAM.Coherence
public import GPAM.DiagonalBound

/-!
# Smooth realization of a positive symbol

At the target point the realization based there vanishes. The column of
strictly lower terms in the change of base point therefore determines the
new field by evaluation on the diagonal. The column cocycle implies
consistency for the resulting field.
-/

public section
noncomputable section

open scoped ContDiff

namespace GPAM.Reconstruction

variable {ι : Type*} {I : Finset ι} {c H : ι → Germ} {γ : ι → ι → Germ}

/-- Evaluate the strict terms in the column from `(s,y)` to `(t,x)` at `(t,x)`. -/
@[expose] def extend (I : Finset ι) (c H : ι → Germ) (s y t x : ℝ) : ℝ :=
  expansion I c H s y t x t x

theorem extend_diagonal (hz : ∀ i ∈ I, ∀ s y, c i s y s y = 0) (s y : ℝ) :
    extend I c H s y s y = 0 := by
  exact Finset.sum_eq_zero fun i hi => by rw [hz i hi, zero_mul]

/-- The cocycle gives exact consistency at all pairs of base points. -/
theorem extend_sub
    (hc : ∀ i ∈ I, ∀ t x s y u v, c i t x s y = c i t x u v +
      ∑ j ∈ I, c j u v s y * γ i j t x u v)
    (hH : ∀ j ∈ I, ∀ u v t x, H j u v t x = ∑ i ∈ I, γ i j t x u v * H i t x t x)
    (s y u v : ℝ) : extend I c H s y - extend I c H u v = expansion I c H s y u v := by
  funext t x
  simp only [Pi.sub_apply, extend, expansion, ← Finset.sum_sub_distrib]
  calc
    _ = ∑ i ∈ I, ∑ j ∈ I, c j u v s y * γ i j t x u v * H i t x t x := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [← sub_mul, hc i hi t x s y u v, add_sub_cancel_left, Finset.sum_mul]
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [hH j hj, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _

theorem extend_reexpands
    (hc : ∀ i ∈ I, ∀ t x s y u v, c i t x s y = c i t x u v +
      ∑ j ∈ I, c j u v s y * γ i j t x u v)
    (hH : ∀ j ∈ I, ∀ u v t x, H j u v t x = ∑ i ∈ I, γ i j t x u v * H i t x t x) :
    Reexpands I (extend I c H) c H :=
  fun s y u v _ => extend_sub hc hH s y u v

/-- On the domain of consistency, vanishing on the diagonal forces this choice. -/
theorem Reexpands.eq_extend {G : Germ} (h : Reexpands I G c H)
    (hz : ∀ t x, G t x t x = 0) {s y t x : ℝ} (hd : parabolicDist t x s y ≤ 2) :
    G s y t x = extend I c H s y t x := by
  have he := congrFun (congrFun (h s y t x hd) t) x
  simpa only [Pi.sub_apply, hz, sub_zero, extend] using he

/-- Joint smoothness in the base and test points. -/
theorem extend_smooth
    (hc : ∀ i ∈ I, ContDiff ℝ ∞ (fun z : (ℝ × ℝ) × ℝ × ℝ => c i z.1.1 z.1.2 z.2.1 z.2.2))
    (hH : ∀ i ∈ I, ContDiff ℝ ∞ (fun z : (ℝ × ℝ) × ℝ × ℝ => H i z.1.1 z.1.2 z.2.1 z.2.2)) :
    ContDiff ℝ ∞ (fun z : (ℝ × ℝ) × ℝ × ℝ => extend I c H z.1.1 z.1.2 z.2.1 z.2.2) := by
  unfold extend expansion
  refine ContDiff.sum fun i hi => ?_
  exact ((hc i hi).comp (contDiff_snd.prodMk contDiff_fst)).mul
    ((hH i hi).comp (contDiff_snd.prodMk contDiff_snd))

theorem extend_smooth_target
    (hc : ∀ i ∈ I, ContDiff ℝ ∞ (fun z : (ℝ × ℝ) × ℝ × ℝ => c i z.1.1 z.1.2 z.2.1 z.2.2))
    (hH : ∀ i ∈ I, ContDiff ℝ ∞ (fun z : (ℝ × ℝ) × ℝ × ℝ => H i z.1.1 z.1.2 z.2.1 z.2.2))
    (s y : ℝ) : ContDiff ℝ ∞ (extend I c H s y).uncurry :=
  (extend_smooth hc hH).comp ((contDiff_const (c := (s,y))).prodMk contDiff_id)

/-- A bound for the first target derivative is needed only in the unit
box about each center. It may depend on the smooth realization. -/
theorem extend_bound_of_fderiv {M : ℝ} (hM : 0 ≤ M)
    (hz : ∀ i ∈ I, ∀ s y, c i s y s y = 0)
    (hc : ∀ i ∈ I, ContDiff ℝ ∞ (fun z : (ℝ × ℝ) × ℝ × ℝ => c i z.1.1 z.1.2 z.2.1 z.2.2))
    (hH : ∀ i ∈ I, ContDiff ℝ ∞ (fun z : (ℝ × ℝ) × ℝ × ℝ => H i z.1.1 z.1.2 z.2.1 z.2.2))
    (hd : ∀ s y t x, |t - s| ≤ 1 → |x - y| ≤ 1 →
      ‖fderiv ℝ (extend I c H s y).uncurry (t,x)‖ ≤ M) :
    CenteredBound (extend I c H) 1 (8 * M) := by
  have hs := extend_smooth_target hc hH
  exact diagonal_bound_of_fderiv hM (fun s y => (hs s y).continuous) (extend_diagonal hz)
    (fun s y t x ht hx => ⟨(hs s y).differentiable (by simp) _, hd s y t x ht hx⟩)

end GPAM.Reconstruction
