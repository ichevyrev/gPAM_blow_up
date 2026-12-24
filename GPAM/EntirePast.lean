module

public import GPAM.EntireConvergence

/-!
# Support, periodicity and exact agreement before the terminal time

These conclusions need only smoothness, causality and periodicity.
Neither compact time support nor growth conditions on the remainder
are required.
-/

@[expose] public section
noncomputable section

open Real Set Filter Topology MeasureTheory
namespace GPAM.Six
open Negative

variable {F f c : ℝ → ℝ} {K : Field} {T S : ℝ}

/-- Spatial periodicity and time support of the two uncentred limits. -/
theorem global_distributions (h : RealBump F f c) (hK : Remainder K) (T : ℝ) (φ : PlaneTest) :
    let d := adjustedLimit F f c K T
    d.noise (φ.translateSpace (2*π)) = d.noise φ ∧
    d.product (φ.translateSpace (2*π)) = d.product φ ∧
    ((∀ p ∈ tsupport φ, p.1-T ∉ Icc (-(log 2)⁻¹) 0) →
      d.noise φ = 0 ∧ d.product φ = 0) := by
  refine ⟨(h.distributions_periodic T φ).1,?_,?_⟩
  · refine periodic_distribution (fun n => product_continuous_global h hK n T) ?_
      (truncation_tendsto_product h hK T) φ
    intro n t x
    simp only [adjustedProduct, Pi.sub_apply, Pi.mul_apply,
      adjustedPotential_periodic hK.periodic _ _ _ _ t x,
      truncNoise_periodic _ _ _ t x,truncCounterterm_periodic _ _ _ t x]
  intro hs
  have hn := RealBump.identify_distribution (φ := φ) (fun n => (h.smooth_truncNoise n T).continuous)
    (h.tendsto_distributions T).1 (fun _ _ => 0)
    (.of_forall fun n p hp => (truncations_outside_band F f c n (hs p hp) p.2).1)
  have hp := RealBump.identify_distribution (φ := φ) (fun n => product_continuous_global h hK n T)
    (truncation_tendsto_product h hK T) (fun _ _ => 0) (.of_forall fun n p hp => by
      obtain ⟨hx,_,hc,_⟩ := truncations_outside_band F f c n (hs p hp) p.2
      simp [adjustedProduct,hx,hc])
  exact ⟨by simpa [adjustedLimit] using hn,by simpa using hp⟩

theorem stable_fields_global (h : RealBump F f c) (hK : Remainder K) (hS : S < T) :
    ∀ᶠ n in atTop, ∀ s ≤ S, truncNoise f n T s = noise f T s ∧
      truncCounterterm c n T s = counterterm c T s ∧
      (adjustedTruncation F f c K T n).Q s = (adjustedLimit F f c K T).Q s := by
  obtain ⟨L,hL,hc,hl⟩ := hK.cut (T-T+(log 2)⁻¹)
  filter_upwards [stable_fields h hL hc hS] with n hn s hs
  have hx := hs.trans hS.le
  exact ⟨(hn s hs).1,(hn s hs).2.1, ((truncation_sameBelow F f c le_rfl hl n).potential s hx).trans
    ((hn s hs).2.2.trans ((limit_sameBelow F f c le_rfl hl).potential s hx).symm)⟩

/-- All six columns on tests supported in the half-space, together with the
common re-expansion matrices on both sectors. -/
def AgreeThrough (D d : Data) (S : ℝ) : Prop :=
  ∀ z : Point, z.1 ≤ S →
    (∀ w : Point, w.1 ≤ S → translate D.Q w z = translate d.Q w z) ∧
    ∀ i : Basis, ∀ φ : PlaneTest, tsupport φ ⊆ {p | p.1 ≤ S} →
      realise D z (unit i) φ = realise d z (unit i) φ ∧
      positive D z (unit i) φ = positive d z (unit i) φ

theorem truncations_agree (h : RealBump F f c) (hK : Remainder K) (hS : S < T) :
    ∀ᶠ n in atTop,
      AgreeThrough (adjustedTruncation F f c K T n) (adjustedLimit F f c K T) S := by
  have hw := smooth_window_global h hK T
  filter_upwards [stable_fields_global h hK hS] with n hn
  let D := adjustedTruncation F f c K T n
  let d := adjustedLimit F f c K T
  have hp (w z : Point) (hw : w.1 ≤ S) (hz : z.1 ≤ S) :
      translate D.Q w z = translate d.Q w z := by
    ext <;> simp [translate,D,d,(hn w.1 hw).2.2,(hn z.1 hz).2.2]
  intro z hz
  refine ⟨fun w hw => hp w z hw hz,?_⟩
  intro i φ hφ
  have ha := smooth_model_global h hK T n
  change realise D z (unit i) φ = realise d z (unit i) φ ∧
        positive D z (unit i) φ = positive d z (unit i) φ
  constructor
  · rw [ha.columns,inducedDistribution_apply (ha.continuous_column z i),
      hw.columns z (hz.trans_lt hS) i φ (fun _ hx => (show _ ≤ S from hφ hx).trans_lt hS)]
    refine integral_congr_ae (ae_of_all _ fun t => integral_congr_ae (ae_of_all _ fun x => ?_))
    by_cases hs : (t,x) ∈ tsupport φ
    · have ht : t ≤ S := hφ hs
      cases i <;> simp only [columnValue,coordinate,(hn t ht).1,(hn t ht).2.1,
        (hn t ht).2.2,(hn z.1 hz).2.2]
    · simp [image_eq_zero_of_notMem_tsupport hs]
  · rw [positive,positive,
      inducedDistribution_apply (u := Function.curry (evaluate D z (unit i)))
        (evaluate_continuous ha.potential.continuous z (unit i)),
      inducedDistribution_apply (u := Function.curry (evaluate d z (unit i)))
        (evaluate_continuous hw.continuous z (unit i))]
    refine integral_congr_ae (ae_of_all _ fun t => integral_congr_ae (ae_of_all _ fun x => ?_))
    by_cases hs : (t,x) ∈ tsupport φ
    · exact congrArg (fun A : Negative.Vector →ₗ[ℝ] Negative.Vector => (A (unit i)).1 * φ (t,x))
        (hp (t,x) z (hφ hs) hz)
    · simp [image_eq_zero_of_notMem_tsupport hs]

end GPAM.Six
