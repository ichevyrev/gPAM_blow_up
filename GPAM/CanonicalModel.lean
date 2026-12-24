module

public import GPAM.WaveBasic

/-!
# Canonical smooth lifts and their one-parameter renormalisation

The potential is specified by the Gaussian convolution with a zero past,
minus the convolution with the model's smooth kernel remainder. A compact
driver does not require the constant subtracted at the second level to
have compact support.
-/

@[expose] public section
noncomputable section

open Real Set Filter Topology MeasureTheory
open scoped ContDiff
namespace GPAM.Six
open Negative

/-- Smooth canonical data with prescribed integrated coordinate. -/
def canonical (ξ Q : Negative.Field) : Data where
  noise := inducedDistribution ξ
  spatial := inducedDistribution (coordinate ξ 0 0)
  product := inducedDistribution (Q * ξ)
  Q := Q

/-- The action of the usual one-dimensional subgroup on the retained symbols. -/
def renorm (κ : ℝ) (d : Data) : Data :=
  { d with product := d.product - inducedDistribution (fun _ _ => κ) }

/-- The full heat potential is taken from a common zero past for the
driver and its potential. The start may depend on the driver. -/
structure CanonicalLift (K ξ : Negative.Field) (d : Data) : Prop where
  smooth : BandKernel ξ
  potential : ContDiff ℝ ∞ d.Q.uncurry
  periodic : ∀ t, Function.Periodic (d.Q t) (2*π)
  integration : ∃ (P : Negative.Field) (b : ℝ), ContDiff ℝ ∞ P.uncurry ∧
    (∀ t, Function.Periodic (P t) (2*π)) ∧
    (∀ t ≤ b, ∀ x, P t x = 0 ∧ ξ t x = 0) ∧
    (∀ t x, scalarHeat P t x = ξ t x) ∧
    (∀ t : ℝ, 0 ≤ t → ∀ x, (P (b+t) x : ℂ) =
      ∫ s in (0:ℝ)..t, heatAverage (t-s) (fun y => (ξ (b+s) y : ℂ)) x) ∧
    d.Q = P - Osc.conv K ξ
  lift : d = canonical ξ d.Q

variable {K ξ Q P : Negative.Field} {d : Data}

theorem renorm_zero (d : Data) : renorm 0 d = d := by
  have hz : inducedDistribution (fun _ _ => 0) = 0 := by
    ext φ
    rw [inducedDistribution_apply continuous_const]
    simp
  simp [renorm,hz]

theorem renorm_add (a b : ℝ) (d : Data) :
    renorm (a+b) d = renorm a (renorm b d) := by
  have he : inducedDistribution (fun _ _ => a + b) =
      inducedDistribution (fun _ _ => a) + inducedDistribution (fun _ _ => b) :=
    inducedDistribution_add (u := fun _ _ => a) (v := fun _ _ => b)
      continuous_const continuous_const
  simp only [renorm, he, sub_sub, add_comm]

/-- At every base point the action subtracts exactly κ on the product
and fixes all five remaining columns and the re-expansion maps. -/
theorem renorm_action (κ : ℝ) (d : Data) (z : Point) :
    (renorm κ d).Q = d.Q ∧
    (∀ v, positive (renorm κ d) z v = positive d z v) ∧
    (∀ w, translate (renorm κ d).Q w z = translate d.Q w z) ∧
    (∀ v, realise (renorm κ d) z v = realise d z v -
      v.2.2 • inducedDistribution (fun _ _ => κ)) := by
  refine ⟨rfl, fun _ => rfl, fun _ => rfl, fun v => ?_⟩
  simp only [realise, renorm, smul_sub]
  abel

theorem canonical_columns (hξ : Continuous ξ.uncurry) (hq : Continuous Q.uncurry)
    (κ : ℝ) (z : Point) (i : Basis) :
    realise (renorm κ (canonical ξ Q)) z (unit i) =
      inducedDistribution (columnValue ξ (fun _ _ => κ) Q z i) := by
  cases i with
  | driver => simp [renorm, canonical, columnValue, realise, unit]
  | space =>
    have e : coordinate ξ z.1 z.2 = coordinate ξ 0 0 - z.2 • ξ := by
      funext t x
      simp [coordinate,sub_mul]
    have hc : Continuous (z.2 • ξ).uncurry := hξ.const_smul z.2
    simp [renorm, canonical, columnValue, realise, unit, e,
      inducedDistribution_sub (coordinate_continuous hξ 0 0) hc, inducedDistribution_smul]
  | product =>
    have e : columnValue ξ (fun _ _ => κ) Q z .product =
        Q * ξ - (fun _ _ => κ) - Q z.1 z.2 • ξ := by
      funext t x
      simp only [columnValue, Pi.sub_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hc : Continuous (Q z.1 z.2 • ξ).uncurry := hξ.const_smul (Q z.1 z.2)
    have ha : Continuous (Q * ξ).uncurry := hq.mul hξ
    have hb : Continuous (Q * ξ - (fun _ _ => κ)).uncurry := ha.sub continuous_const
    have hk : Continuous (Function.uncurry (fun (_ _ : ℝ) => κ)) := continuous_const
    simp [renorm, canonical, realise, unit, e, inducedDistribution_sub hb hc,
      inducedDistribution_sub ha hk, inducedDistribution_smul]

theorem CanonicalLift.columns (h : CanonicalLift K ξ d) (κ : ℝ) (z : Point) (i : Basis) :
    realise (renorm κ d) z (unit i) =
      inducedDistribution (columnValue ξ (fun _ _ => κ) d.Q z i) := by
  exact (congrArg (fun e => realise (renorm κ e) z (unit i)) h.lift).trans
    (canonical_columns h.smooth.smooth.continuous h.potential.continuous κ z i)

end GPAM.Six
