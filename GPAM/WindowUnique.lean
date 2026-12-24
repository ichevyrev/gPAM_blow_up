module

public import GPAM.SmoothWindow
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! # Uniqueness of the smooth data on a window

The driver and centered-product columns determine their continuous representatives
from tests supported in the window. At the base point they recover the driver and
the negative of the subtraction, respectively. -/

public section

open MeasureTheory Set
open scoped ContDiff

namespace GPAM.Six
open Negative

private theorem eqOn_of_tests {u v : Field} {U : Set Point} (hU : IsOpen U)
    (hu : ContinuousOn u.uncurry U) (hv : ContinuousOn v.uncurry U)
    (h : ∀ φ : PlaneTest, tsupport φ ⊆ U →
      (∫ t, ∫ x, u t x * φ (t,x)) = ∫ t, ∫ x, v t x * φ (t,x)) :
    EqOn u.uncurry v.uncurry U := by
  have : Measure.IsOpenPosMeasure (volume : Measure Point) := by
    rw [Measure.volume_eq_prod]
    infer_instance
  refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ hU hu hv
  rw [Filter.EventuallyEq, ae_restrict_iff' hU.measurableSet]
  suffices he : ∀ᵐ p ∂volume, p ∈ U → (u.uncurry - v.uncurry) p = 0 by
    simpa only [Pi.sub_apply, sub_eq_zero] using he
  refine hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    ((hu.sub hv).locallyIntegrableOn hU.measurableSet) ?_
  intro g hg hc hs
  have hi {w : Field} (hw : ContinuousOn w.uncurry U) :
      Integrable (fun p => w.uncurry p * g p) (volume.prod volume) := by
    apply (integrableOn_iff_integrable_of_support_subset (s := tsupport g) ?_).mp
    · exact ((hw.mono hs).mul hg.continuous.continuousOn).integrableOn_compact hc
    · intro p hp
      exact subset_tsupport g (right_ne_zero_of_mul (Function.mem_support.mp hp))
  have he (p : Point) : g p • (u.uncurry - v.uncurry) p =
      u.uncurry p * g p - v.uncurry p * g p := by
    rw [Pi.sub_apply, smul_eq_mul, mul_comm, sub_mul]
  simp_rw [he]
  rw [Measure.volume_eq_prod, integral_sub (hi hu) (hi hv), integral_prod _ (hi hu),
    integral_prod _ (hi hv), sub_eq_zero]
  exact h ⟨g, hg, hc, fun _ _ => trivial⟩ hs

variable {d : Data} {ξ C ξ' C' : Field} {T : ℝ}

/-- The smooth representatives, hence the reconstructed forcing, are intrinsic to the model. -/
theorem SmoothWindow.unique (h : SmoothWindow d ξ C T) (h' : SmoothWindow d ξ' C' T)
    (t : ℝ) (ht : t < T) : ξ t = ξ' t ∧ C t = C' t := by
  have hU : IsOpen {p : Point | p.1 < T} := isOpen_lt continuous_fst continuous_const
  have he (x : ℝ) (i : Basis) (φ : PlaneTest) (hφ : tsupport φ ⊆ {p | p.1 < T}) :=
    (h.columns (t,x) ht i φ hφ).symm.trans (h'.columns (t,x) ht i φ hφ)
  constructor
  · funext x
    exact eqOn_of_tests hU h.driver.continuousOn h'.driver.continuousOn
      (he x .driver) (show (t,x) ∈ {p : Point | p.1 < T} from ht)
  · funext x
    have hc {η B : Field} (hw : SmoothWindow d η B T) :
        ContinuousOn (columnValue η B d.Q (t,x) .product).uncurry {p | p.1 < T} :=
      ((hw.potential.continuousOn.sub continuousOn_const).mul hw.driver.continuousOn).sub
        hw.subtraction.continuousOn
    have hprod := eqOn_of_tests hU (hc h) (hc h') (he x .product)
      (show (t,x) ∈ {p : Point | p.1 < T} from ht)
    simpa [columnValue] using hprod

end GPAM.Six
