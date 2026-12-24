module

public import GPAM.SmoothAdjusted
public import GPAM.SixModel
public import GPAM.SixJets

/-!
# Smooth presentations of a model

The three forcing columns are identified as distributions on every
smooth window. Their values there determine the reconstruction used in
the projected equation. All truncations use the very same heat equation
and the very same smooth remainder.
-/

@[expose] public section
noncomputable section

open Real Set Filter Topology
open scoped ContDiff
namespace GPAM.Six
open Negative

/-- Smooth forcing columns based at z, in the order used by Negative.Basis. -/
def columnValue (ξ C Q : Field) (z : Point) : Basis → Field
  | .driver => ξ
  | .space => coordinate ξ z.1 z.2
  | .product => fun t x => (Q t x - Q z.1 z.2) * ξ t x - C t x

/-- K denotes the smooth remainder, written K-hat in the manuscript.
The unadjusted heat potential is specified by its classical equation,
spatial periodicity and vanishing in the remote past. -/
structure SmoothModel (d : Data) (ξ C K : Field) (T : ℝ) : Prop where
  driver : ContDiff ℝ ∞ ξ.uncurry
  subtraction : ContDiff ℝ ∞ C.uncurry
  potential : ContDiff ℝ ∞ d.Q.uncurry
  period : ∀ t, Function.Periodic (ξ t) (2*π) ∧ Function.Periodic (C t) (2*π) ∧
    Function.Periodic (d.Q t) (2*π)
  support : ∀ t, t-T ∉ Icc (-(log 2)⁻¹) 0 → ∀ x, ξ t x = 0 ∧ C t x = 0
  integration : ∃ P : Field, ContDiff ℝ ∞ P.uncurry ∧
    (∀ t, Function.Periodic (P t) (2*π)) ∧ (∃ b, ∀ t < b, ∀ x, P t x = 0) ∧
    (∀ t x, scalarHeat P t x = ξ t x) ∧ d.Q = P - kernelConv K ξ T
  columns : ∀ z i, realise d z (unit i) = inducedDistribution (columnValue ξ C d.Q z i)

/-- The model may be singular after the window. No value of a distribution
on the diagonal at a singular point is used. -/
structure SmoothWindow (d : Data) (ξ C : Field) (T : ℝ) : Prop where
  driver : ContDiffOn ℝ ∞ ξ.uncurry {p | p.1 < T}
  subtraction : ContDiffOn ℝ ∞ C.uncurry {p | p.1 < T}
  potential : ContDiffOn ℝ ∞ d.Q.uncurry {p | p.1 < T}
  continuous : Continuous d.Q.uncurry
  columns : ∀ z : Point, z.1 < T → ∀ i, ∀ φ : PlaneTest, tsupport φ ⊆ {p | p.1 < T} →
    realise d z (unit i) φ = ∫ t, ∫ x, columnValue ξ C d.Q z i t x * φ (t,x)

variable {F f c : ℝ → ℝ} {K ξ C : Field} {T S : ℝ} {d : Data}

theorem SmoothWindow.restrict (h : SmoothWindow d ξ C T) (hS : S ≤ T) :
    SmoothWindow d ξ C S :=
  ⟨h.driver.mono (fun _ hp => lt_of_lt_of_le hp hS),
    h.subtraction.mono (fun _ hp => lt_of_lt_of_le hp hS),
    h.potential.mono (fun _ hp => lt_of_lt_of_le hp hS), h.continuous,
    fun z hz i φ hφ => h.columns z (hz.trans_le hS) i φ
      (fun _ hp => lt_of_lt_of_le (hφ hp) hS)⟩

theorem SmoothModel.continuous_column (h : SmoothModel d ξ C K T) (z : Point) (i : Basis) :
    Continuous (columnValue ξ C d.Q z i).uncurry := by
  cases i with
  | driver => exact h.driver.continuous
  | space => exact coordinate_continuous h.driver.continuous z.1 z.2
  | product => exact ((h.potential.continuous.sub continuous_const).mul
      h.driver.continuous).sub h.subtraction.continuous

theorem smooth_model (h : RealBump F f c) (hK : BandKernel K) (T : ℝ) (n : ℕ) :
    SmoothModel (adjustedTruncation F f c K T n) (truncNoise f n T)
      (truncCounterterm c n T) K T := by
  obtain ⟨b,_,hzero⟩ := heatPotential_zero F T
  refine ⟨h.smooth_truncNoise n T, h.smooth_truncCounterterm n T, h.smooth_adjustedPotential hK n T,
    fun t => ⟨truncNoise_periodic _ _ _ _, truncCounterterm_periodic _ _ _ _,
      adjustedPotential_periodic hK.periodic _ _ _ _ _⟩, ?_,
    ⟨heatPotential F n T, h.smooth_heatPotential n T, heatPotential_periodic F n T,
      ⟨b,fun t ht => hzero t ht n⟩, h.heatPotential_eq n T, rfl⟩, ?_⟩
  · intro t ht x
    have e := truncations_outside_band F f c n ht x
    exact ⟨e.1,e.2.2.1⟩
  intro z i
  cases i with
  | driver => simp [columnValue, realise, unit, adjustedTruncation]
  | space => simp [columnValue, realise, unit, adjustedTruncation, h.coordinate_distribution]
  | product => exact adjusted_realise h hK T n z

/-- All three smooth data, including the potential, stabilize simultaneously. -/
theorem stable_fields (h : RealBump F f c) (hK : BandKernel K)
    (hc : ∀ τ < 0, K τ = 0) (hS : S < T) :
    ∀ᶠ n in atTop, ∀ s ≤ S, truncNoise f n T s = noise f T s ∧
      truncCounterterm c n T s = counterterm c T s ∧
      (adjustedTruncation F f c K T n).Q s = (adjustedLimit F f c K T).Q s := by
  filter_upwards [h.eventually_truncations_eq_past hS, h.adjusted_limit_past hK hc hS]
    with n hn hq s hs
  exact ⟨(hn s hs).1,(hn s hs).2.2.1,hq s hs⟩

theorem smooth_window (h : RealBump F f c) (hK : BandKernel K)
    (hc : ∀ τ < 0, K τ = 0) (T : ℝ) :
    SmoothWindow (adjustedLimit F f c K T) (noise f T) (counterterm c T) T := by
  obtain ⟨_,_,hq⟩ := (adjusted_convergence h hK T (p := 5/4) (by norm_num)
    (by norm_num)).integrated
  refine ⟨h.contDiffOn_noise T, h.contDiffOn_counterterm T, h.smooth_adjustedLimit hK hc T,
    continuous_potential (by norm_num : (0:ℝ) < 2-5/4) hq, ?_⟩
  intro z hz i φ hφ
  obtain ⟨s,hs,hb⟩ := RealBump.before_bound hφ
  have ht := adjusted_realise_tendsto h hK T z i
  simp_rw [(smooth_model h hK T _).columns] at ht
  apply RealBump.identify_distribution (fun n => (smooth_model h hK T n).continuous_column z i) ht
  filter_upwards [stable_fields h hK hc (max_lt hs hz)] with n hn p hp
  obtain ⟨hξ,hC,hQ⟩ := hn p.1 ((hb _ hp).trans (le_max_left ..))
  have hz' := (hn z.1 (le_max_right ..)).2.2
  cases i <;> simp only [columnValue, coordinate, hξ,hC,hQ,hz']

end GPAM.Six
