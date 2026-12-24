module

public import GPAM.SmoothWindow

/-!
# Descent to the spatial circle

The column X alone changes when a test is translated by one spatial period.
Translating the base point at the same time restores every column. These
identities persist under model convergence, including at the terminal time.
-/

@[expose] public section
noncomputable section

open Real Filter Topology MeasureTheory
namespace GPAM.Six
open Negative

/-- Shift the base point by one spatial period on the cover. -/
def shift (z : Point) : Point := (z.1, z.2 + 2 * π)

/-- Compatibility of all six columns with the spatial circle. -/
structure PeriodicModel (d : Data) : Prop where
  potential : ∀ t, Function.Periodic (d.Q t) (2 * π)
  transport : ∀ w z, translate d.Q (shift w) (shift z) = translate d.Q w z
  solution : ∀ z i (φ : PlaneTest),
    positive d z (unit i) (φ.translateSpace (2 * π)) = positive d (shift z) (unit i) φ
  forcing : ∀ z i (φ : PlaneTest),
    realise d z (unit i) (φ.translateSpace (2 * π)) = realise d (shift z) (unit i) φ

variable {d : Data} {D : ℕ → Data} {Q ξ C K : Negative.Field} {T β : ℝ}

theorem translate_periodic (h : ∀ t, Function.Periodic (Q t) (2 * π)) (w z : Point) :
    translate Q (shift w) (shift z) = translate Q w z := by
  ext <;> simp [translate, shift, h _ _]

private theorem column_periodic {u : Point → Negative.Field}
    (hu : ∀ z, Continuous (u z).uncurry)
    (hp : ∀ z t x, u (shift z) t (x + 2 * π) = u z t x) (z : Point) (φ : PlaneTest) :
    inducedDistribution (u z) (φ.translateSpace (2 * π)) = inducedDistribution (u (shift z)) φ := by
  rw [inducedDistribution_apply (hu z), inducedDistribution_apply (hu (shift z))]
  congr 1
  funext t
  rw [← integral_add_right_eq_self (fun x => u (shift z) t x * φ (t,x)) (2 * π)]
  simp only [hp, PlaneTest.translateSpace_apply]

theorem SmoothModel.periodic (h : SmoothModel d ξ C K T) : PeriodicModel d := by
  have hp (t : ℝ) := (h.period t).2.2
  refine ⟨hp, translate_periodic hp, ?_, ?_⟩
  · intro z i φ
    refine column_periodic (u := fun y => Function.curry (evaluate d y (unit i)))
      (fun y => evaluate_continuous h.potential.continuous y _) ?_ z φ
    intro y t x
    exact congrArg (fun L : Negative.Vector →ₗ[ℝ] Negative.Vector => (L (unit i)).1)
      (translate_periodic hp (t,x) y)
  intro z i φ
  rw [h.columns, h.columns]
  refine column_periodic (u := fun y => columnValue ξ C d.Q y i)
    (fun y => h.continuous_column y i) ?_ z φ
  intro y t x
  cases i <;> simp [shift, columnValue, coordinate, (h.period t).1 x, (h.period t).2.1 x, hp _ _]

private theorem periodic_limit {U : ℕ → Point → PlaneDistribution} {u : Point → PlaneDistribution}
    (ht : ∀ z, Tendsto (fun n => U n z) atTop (𝓝 (u z)))
    (hp : ∀ n z (φ : PlaneTest), U n z (φ.translateSpace (2 * π)) = U n (shift z) φ)
    (z : Point) (φ : PlaneTest) :
    u z (φ.translateSpace (2 * π)) = u (shift z) φ := by
  have hc (ψ : PlaneTest) : Continuous (fun V : PlaneDistribution => V ψ) := continuous_eval_const _
  exact tendsto_nhds_unique ((((hc _).tendsto _).comp (ht z)).congr (fun n => hp n z φ))
    (((hc _).tendsto _).comp (ht (shift z)))

theorem ModelConvergence.periodic (h : ModelConvergence D d β)
    (hp : ∀ n, PeriodicModel (D n)) : PeriodicModel d := by
  have ht (t x : ℝ) : Tendsto (fun n => (D n).Q t x) atTop (𝓝 (d.Q t x)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [h.negative.potential_converges _ (half_pos hε)] with n hn
    rw [Real.dist_eq]
    exact (hn.bound t x).trans_lt (half_lt_self hε)
  have hq (t : ℝ) : Function.Periodic (d.Q t) (2 * π) := fun x =>
    tendsto_nhds_unique ((ht t _).congr (fun n => (hp n).potential t x)) (ht t x)
  exact ⟨hq, translate_periodic hq,
    fun z i => periodic_limit (fun w => h.positive_distributions w i)
      (fun n w => (hp n).solution w i) z,
    fun z i => periodic_limit (fun w => h.negative.distributions w i)
      (fun n w => (hp n).forcing w i) z⟩

theorem periodic_model {F f c : ℝ → ℝ} (h : RealBump F f c) (hK : BandKernel K) (T : ℝ) :
    PeriodicModel (adjustedLimit F f c K T) ∧
      ∀ n, PeriodicModel (adjustedTruncation F f c K T n) := by
  have hp (n : ℕ) := (smooth_model h hK T n).periodic
  exact ⟨(model_convergence h hK T (β := 5/4) (by norm_num) (by norm_num)).periodic hp, hp⟩

end GPAM.Six
