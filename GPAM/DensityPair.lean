module

public import GPAM.DensityHeat
public import GPAM.StripConvergence

/-!
# Smooth lifts with arbitrary compact-time periodic input

The two input fields can have unrelated supports. The same prescribed
global remainder is used for the target pair and every canonical lift.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Real Set Topology
open scoped ContDiff

namespace GPAM.Six
open Negative Osc

variable {ξ C Q Q' K L v : Field} {B S : ℝ}

/-- The integrated coordinate for the splitting with smooth remainder K. -/
def smoothPotential (K ξ : Field) := gaussianPotential ξ - conv K ξ

/-- Smooth lift with variable subtraction C and prescribed potential Q. -/
def smoothPair (ξ C Q : Field) : Data :=
  { canonical ξ Q with product := inducedDistribution (Q * ξ) - inducedDistribution C }

/-- The target model of Lemma 4.2. -/
def pairModel (K ξ C : Field) : Data := smoothPair ξ C (smoothPotential K ξ)

/-- The canonical lift uses the usual product and the causal heat convolution. -/
theorem gaussian_lift (hK : Remainder K) (hξ : BandKernel ξ) :
    CanonicalLift K ξ (canonical ξ (smoothPotential K ξ)) := by
  obtain ⟨B,hb⟩ := hξ.band
  have hz (t : ℝ) (ht : t ≤ -B-1) (x : ℝ) :
      gaussianPotential ξ t x = 0 ∧ ξ t x = 0 :=
    ⟨congrFun (gaussian_past hb (by linarith : t < -B)) x,
      congrFun (hb t (by linarith [neg_le_abs t])) x⟩
  refine ⟨hξ, (gaussian_smooth hξ).sub (global_conv_smooth hK hξ),
    fun t => (gaussian_periodic hξ t).sub (global_conv_periodic hK ξ t),
    ⟨gaussianPotential ξ,-B-1,gaussian_smooth hξ,gaussian_periodic hξ,hz,
      fun t x => congrFun (congrFun (gaussian_heat hξ) t) x,?_,rfl⟩,rfl⟩
  intro t ht x
  have ha := heat_formula_from_zero (gaussian_smooth hξ) (gaussian_periodic hξ)
    (fun y => (hz _ le_rfl y).1) t ht x
  rwa [gaussian_heat hξ] at ha

/-- The formula for the three forcing symbols is local in the subtraction.
In particular, C need not vanish anywhere. -/
theorem smoothPair_realise (hξ : BandKernel ξ) (hC : Continuous C.uncurry)
    (hQ : ContDiff ℝ ∞ Q.uncurry) (z : Point) (i : Basis) :
    realise (smoothPair ξ C Q) z (unit i) = inducedDistribution (columnValue ξ C Q z i) := by
  cases i with
  | driver => simp [columnValue,realise,unit,smoothPair,canonical]
  | space =>
    simpa only [realise,unit,renorm,smoothPair,canonical,columnValue,zero_smul] using
      canonical_columns hξ.smooth.continuous hQ.continuous 0 z .space
  | product =>
    have hc : Continuous (Q * ξ).uncurry := hQ.continuous.mul hξ.smooth.continuous
    have hs : Continuous (Q z.1 z.2 • ξ).uncurry := hξ.smooth.continuous.const_smul (Q z.1 z.2)
    have he : columnValue ξ C Q z .product =
        Q * ξ - C - Q z.1 z.2 • ξ := by
      funext t x
      simp only [columnValue,Pi.sub_apply,Pi.mul_apply,Pi.smul_apply,smul_eq_mul]
      ring
    have hc' : Continuous (Q * ξ - C).uncurry := hc.sub hC
    simp only [he,inducedDistribution_sub hc' hs,
      inducedDistribution_sub hc hC,inducedDistribution_smul]
    simp [realise,unit,smoothPair,canonical]

theorem smoothPair_columns (hξ : BandKernel ξ) (hC : BandKernel C)
    (hQ : ContDiff ℝ ∞ Q.uncurry) : Columns (smoothPair ξ C Q) ξ C :=
  ⟨hξ,hC,hQ,smoothPair_realise hξ hC.smooth.continuous hQ⟩

theorem pairModel_columns (hK : Remainder K) (hξ : BandKernel ξ) (hC : BandKernel C) :
    Columns (pairModel K ξ C) ξ C :=
  smoothPair_columns hξ hC (gaussian_lift hK hξ).potential

/-- These identities descend to the cylinder for every continuous periodic C. -/
theorem pairModel_periodic_of_continuous (hK : Remainder K) (hξ : BandKernel ξ)
    (hC : Continuous C.uncurry) (hp : ∀ t, Function.Periodic (C t) (2*π)) :
    PeriodicModel (pairModel K ξ C) := by
  have h := gaussian_lift hK hξ
  have hc (z : Point) (i : Basis) : Continuous (columnValue ξ C (smoothPotential K ξ) z i).uncurry := by
    cases i with
    | driver => exact hξ.smooth.continuous
    | space => exact coordinate_continuous hξ.smooth.continuous z.1 z.2
    | product => exact ((h.potential.continuous.sub continuous_const).mul hξ.smooth.continuous).sub hC
  let d := pairModel K ξ C
  have hq : ∀ t, Function.Periodic (d.Q t) (2*π) := (gaussian_lift hK hξ).periodic
  refine ⟨hq,translate_periodic hq,?_,fun z i φ => ?_⟩
  · intro z i φ
    rw [positive,positive,
      inducedDistribution_apply (u := Function.curry (evaluate d z (unit i)))
        (evaluate_continuous h.potential.continuous z (unit i)),
      inducedDistribution_apply (u := Function.curry (evaluate d (shift z) (unit i)))
        (evaluate_continuous h.potential.continuous (shift z) (unit i))]
    congr 1
    funext t
    simp only [Function.curry, PlaneTest.translateSpace_apply]
    rw [← integral_add_right_eq_self (fun x =>
      evaluate d (shift z) (unit i) (t,x) * φ (t,x)) (2 * π)]
    have he (x : ℝ) : evaluate d (shift z) (unit i) (t,x+2*π) = evaluate d z (unit i) (t,x) :=
      congrArg (fun L : Negative.Vector →ₗ[ℝ] Negative.Vector => (L (unit i)).1)
        (translate_periodic hq (t,x) z)
    simp only [he]
  have he (p : Point) : realise (pairModel K ξ C) p (unit i) =
      inducedDistribution (columnValue ξ C (smoothPotential K ξ) p i) :=
    smoothPair_realise hξ hC h.potential p i
  rw [he, he, inducedDistribution_apply (hc z i), inducedDistribution_apply (hc (shift z) i)]
  congr 1
  funext t
  rw [← integral_add_right_eq_self (fun x =>
    columnValue ξ C (smoothPotential K ξ) (shift z) i t x * φ (t,x)) (2 * π)]
  unfold d at hq
  change ∀ t, Function.Periodic (smoothPotential K ξ t) (2*π) at hq
  cases i <;> simp [columnValue,coordinate,shift,hq _ _,hξ.periodic _ _,hp _ _,
    PlaneTest.translateSpace_apply]

/-- On a smooth pair the subgroup adds a constant to the existing subtraction. -/
theorem renorm_pair (K ξ C : Field) (hC : Continuous C.uncurry) (κ : ℝ) :
    renorm κ (pairModel K ξ C) = pairModel K ξ (C + fun _ _ => κ) := by
  simp only [renorm,pairModel,smoothPair,
    inducedDistribution_add (u := C) (v := fun _ _ => κ) hC continuous_const,sub_add_eq_sub_sub]

theorem canonical_sameBelow (hb : ∀ t, S < |t| → ξ t = 0)
    (he : ∀ t ≤ S, Q t = Q' t) : SameBelow S (canonical ξ Q) (canonical ξ Q') := by
  have hp : Q * ξ = Q' * ξ := by
    funext t x
    rcases le_or_gt t S with ht | ht
    · simp [he t ht]
    · simp [hb t (ht.trans_le (le_abs_self t))]
  exact ⟨rfl,rfl,congrArg inducedDistribution hp, he⟩

theorem canonical_cut (hξ : BandKernel ξ) (hb : ∀ t, S < |t| → ξ t = 0)
    (he : ∀ t ≤ S+S, L t = K t) :
    ∀ t ≤ S, smoothPotential K ξ t = (packet (S+S) ξ - conv L ξ) t := by
  intro t ht
  simp only [smoothPotential, Pi.sub_apply, conv_sameBelow hb he t ht,
    gaussian_packet hξ hb (add_le_add_left ht S)]

theorem pairModel_cut (hξ : BandKernel ξ) (hb : ∀ t, S < |t| → ξ t = 0)
    (he : ∀ t ≤ S+S, L t = K t) (C : Field) :
    SameBelow S (pairModel K ξ C) (smoothPair ξ C (packet (S+S) ξ - conv L ξ)) := by
  have h := canonical_sameBelow hb (canonical_cut hξ hb he)
  exact ⟨h.noise,h.spatial,congrArg (· - inducedDistribution C) h.product,h.potential⟩

end GPAM.Six
