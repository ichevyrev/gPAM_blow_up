module

public import GPAM.LocalTopology
import GPAM.WaveProducts

/-!
# Global model estimates for renormalised canonical lifts

A bounded smooth driver and a globally Hölder potential give bounds on all six
columns on the cover. The product estimate allows a constant subtraction κ
on the entire time axis.
-/

public section

open Real MeasureTheory
namespace GPAM.Six
open Negative

/-- Global bounds for one model in the two sectors. The same re-expansion
estimate applies to the positive sector by `degree_gap`. -/
structure ModelBounds (d : Data) (β : ℝ) : Prop where
  potential : ∃ C : ℝ, 0 < C ∧ ParabolicHolder d.Q (2-β) C
  forcing : ∀ i, ∃ C : ℝ, 0 < C ∧ Tested (fun z => realise d z (unit i)) (degree β i) C
  solution : ∀ i, ∃ C : ℝ, 0 < C ∧
    Tested (fun z => positive d z (unit i)) (positiveDegree β i) C
  reexpansion : ∃ C : ℝ, 0 < C ∧ ∀ w z i, |entry d.Q w z i| ≤
    C * parabolicDist w.1 w.2 z.1 z.2 ^ (degree β i - degree β .driver)

variable {K ξ Q : Negative.Field} {d : Data} {β : ℝ}

private theorem continuous_columnValue (hξ : Continuous ξ.uncurry) (hc : Continuous Q.uncurry)
    (κ : ℝ) (z : Point) (i : Basis) :
    Continuous (columnValue ξ (fun _ _ => κ) Q z i).uncurry :=
  match i with
  | .driver => hξ
  | .space => coordinate_continuous hξ z.1 z.2
  | .product => ((hc.sub continuous_const).mul
      hξ).sub continuous_const

private theorem canonical_forcing_bound (h : BandKernel ξ) (hc : Continuous Q.uncurry)
    (κ : ℝ) (hb : 1 < β)
    {C : ℝ} (hC : 0 < C) (hq : ParabolicHolder Q (2-β) C) (i : Basis) :
    ∃ B : ℝ, 0 < B ∧ Tested (fun z => realise (renorm κ (canonical ξ Q)) z (unit i)) (degree β i) B := by
  obtain ⟨M, hM, hm⟩ := h.bounded
  have hs : Osc.Small ξ (-β) (4*M) := Osc.Small.of_bound (by linarith) hM.le hm
  have hξ := h.smooth.continuous
  simp_rw [canonical_columns hξ hc κ]
  cases i with
  | driver =>
    exact ⟨4*M, by positivity, tested_of_bound (u := fun _ _ => ξ)
      ⟨fun _ _ => hξ, hs⟩⟩
  | space =>
    exact ⟨8*(4*M), by positivity, tested_of_bound (u := coordinate ξ)
      (hs.coordinate hξ)⟩
  | product =>
    refine ⟨4 * ((C+C)*M + |κ|), by positivity,
      tested_of_bound (u := fun s y => columnValue ξ (fun _ _ => κ) Q (s,y) .product)
        ⟨fun s y => continuous_columnValue hξ hc κ (s,y) .product, ?_⟩⟩
    refine fun φ hφ δ hδ hd s y => Osc.Small.of_bound
      (p := 2-2*β) (by linarith) (by positivity : 0 ≤ (C+C)*M + |κ|) ?_ φ hφ δ hδ hd s y
    exact fun t x => (abs_sub ((Q t x - Q s y) * ξ t x) κ).trans (add_le_add
      ((abs_mul _ _).le.trans (mul_le_mul
        ((abs_sub ..).trans (add_le_add (hq.bound t x) (hq.bound s y))) (hm t x)
        (abs_nonneg _) (by positivity))) le_rfl)

theorem canonical_model_bounds (h : BandKernel ξ) (hQ : Continuous Q.uncurry)
    (κ : ℝ) (hb : 1 < β) (hb' : β < 4/3)
    (hq : ∃ C : ℝ, 0 < C ∧ ParabolicHolder Q (2-β) C) :
    ModelBounds (renorm κ (canonical ξ Q)) β :=
  hq.elim fun C ⟨hC, hc⟩ =>
    ⟨hq, canonical_forcing_bound h hQ κ hb hC hc,
      fun i => ⟨4 * 2 ^ positiveDegree β i * max 1 C, by positivity,
        positive_bound (d := renorm κ (canonical ξ Q)) (by linarith : β < 2) hc i⟩,
      ⟨max 1 C, by positivity, entry_bound hc⟩⟩

namespace CanonicalLift

theorem continuous_column (h : CanonicalLift K ξ d) (κ : ℝ) (z : Point) (i : Basis) :
    Continuous (columnValue ξ (fun _ _ => κ) d.Q z i).uncurry :=
  continuous_columnValue h.smooth.smooth.continuous h.potential.continuous κ z i

theorem model_identities (h : CanonicalLift K ξ d) (κ : ℝ) :
    ModelIdentities (renorm κ d) :=
  identities _ h.potential.continuous

private theorem shift_pair {u v : Negative.Field} (hu : Continuous u.uncurry)
    (hv : Continuous v.uncurry) (hp : ∀ t x, v t (x + 2 * π) = u t x)
    (φ : PlaneTest) : inducedDistribution u (φ.translateSpace (2 * π)) = inducedDistribution v φ := by
  rw [inducedDistribution_apply hu, inducedDistribution_apply hv]
  refine congrArg (fun f : ℝ → ℝ => ∫ t, f t) (funext fun t => ?_)
  simpa only [hp, PlaneTest.translateSpace_apply] using
    integral_add_right_eq_self (fun x => v t x * φ (t,x)) (2 * π)

theorem periodic_model (h : CanonicalLift K ξ d) (κ : ℝ) :
    PeriodicModel (renorm κ d) := by
  refine ⟨h.periodic, translate_periodic h.periodic, fun z i φ => ?_, fun z i φ => ?_⟩
  · refine shift_pair (u := Function.curry (evaluate d z (unit i)))
      (v := Function.curry (evaluate d (shift z) (unit i)))
      (evaluate_continuous h.potential.continuous z _)
      (evaluate_continuous h.potential.continuous (shift z) _) (fun t x => ?_) φ
    exact congrArg (fun L : Negative.Vector →ₗ[ℝ] Negative.Vector => (L (unit i)).1)
      (translate_periodic h.periodic (t,x) z)
  rw [h.columns, h.columns]
  refine shift_pair (h.continuous_column κ z i) (h.continuous_column κ (shift z) i)
    (fun t x => ?_) φ
  cases i <;> simp [shift, columnValue, coordinate, h.smooth.periodic t x, h.periodic _ _]

end CanonicalLift
end GPAM.Six
