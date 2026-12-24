module

public import GPAM.EntireTruncation

/-!
# Uniform convergence of all six columns

The smooth remainder is fixed globally and has bounded derivatives.
The estimates apply to the entire cylinder with a single constant.
-/

@[expose] public section
noncomputable section

open Real Set Filter Topology MeasureTheory
namespace GPAM.Six
open Negative

variable {F f c : ℝ → ℝ} {K : Field} {T p : ℝ}

theorem truncation_tendsto_potential (h : RealBump F f c) (hK : Remainder K) (hk : BoundedPartials K)
    (T : ℝ) (s y : ℝ) :
    Tendsto (fun n => adjustedPotential F f K n T s y) atTop
      (𝓝 ((adjustedLimit F f c K T).Q s y)) := by
  apply tendsto_holderLimit (a := 2 - 5/4)
  intro ε hε
  refine h.holder_Q_cauchy (T := T) (p := 5/4) (by norm_num) (by norm_num) ?_ hε
  intro η hη
  obtain ⟨J,hJ⟩ := hK.correction_cauchy hk h hη
  exact ⟨J,hJ T⟩

theorem entire_negative (h : RealBump F f c) (hK : Remainder K) (hk : BoundedPartials K)
    (T : ℝ) (hp : 1 < p) (hp' : p < 4/3) :
    ConvergesTo (adjustedTruncation F f c K T) (adjustedLimit F f c K T) p := by
  obtain ⟨B,hB,hb⟩ := hK.correction_bounds hk h
  obtain ⟨C,hC,hc⟩ := h.holder_Q hp hp' hB
  have hh : ParabolicHolder (adjustedLimit F f c K T).Q (2-p) C :=
    ParabolicHolder.of_tendsto (truncation_tendsto_potential h hK hk T)
      (Eventually.of_forall fun n => hc T n _ (hb T n).1 (hb T n).2)
  have he (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop, ParabolicHolder
      ((adjustedTruncation F f c K T n).Q - (adjustedLimit F f c K T).Q) (2-p) ε :=
    eventually_atTop.2 (hK.holder_limit hk h T hp hp' hε)
  obtain ⟨A,hA,hb'⟩ := hK.second_bound hk h hp hp'
  have hold := convergence h T hp hp'
  refine ⟨range_symbol hp hp', ⟨C,hC,hh⟩, he, ?_, ?_, truncation_tendsto_forcing h hK T,
    ⟨max 1 C,by positivity,entry_bound hh⟩, ?_⟩
  · intro i
    cases i with
    | driver =>
      simpa [realise, unit, adjustedLimit, limiting] using hold.testing .driver
    | space =>
      simpa [realise, unit, adjustedLimit, limiting] using hold.testing .space
    | product =>
      refine ⟨A,hA,fun φ hφ δ hδ hd z => ?_⟩
      have hv : Continuous (fun d : PlaneDistribution => d (φ.rescaled hφ hδ z.1 z.2)) :=
        continuous_eval_const _
      apply le_of_tendsto ((hv.tendsto _).comp
        (truncation_tendsto_forcing h hK T z .product)).abs
      filter_upwards with n
      simp only [Function.comp_apply, realise_product_global h hK]
      exact tested_of_bound (hb' T n) φ hφ δ hδ hd z
  · intro i ε hε
    cases i with
    | driver =>
      simpa [realise, unit, adjustedLimit, limiting, adjustedTruncation, truncation] using
        hold.testing_error .driver ε hε
    | space =>
      simpa [realise, unit, adjustedLimit, limiting, adjustedTruncation, truncation] using
        hold.testing_error .space ε hε
    | product =>
      obtain ⟨J,hJ⟩ := h.secondLevel_cauchy hp hp' hB
        (Q := fun n => adjustedPotential F f K n T) (fun n => (hb T n).1)
        (fun η hη => by
          obtain ⟨L,hL⟩ := hK.correction_cauchy hk h hη
          exact ⟨L,fun m hm n hn => (hL T m hm n hn).1⟩) ε hε
      filter_upwards [eventually_ge_atTop J] with n hn φ hφ δ hδ hd z
      have hv : Continuous (fun d : PlaneDistribution => d (φ.rescaled hφ hδ z.1 z.2)) :=
        continuous_eval_const _
      apply le_of_tendsto ((hv.tendsto _).comp
        (tendsto_const_nhds.sub (truncation_tendsto_forcing h hK T z .product))).abs
      filter_upwards [eventually_ge_atTop J] with m hm
      simp only [Function.comp_apply, realise_product_global h hK]
      rw [← inducedDistribution_sub ((hb' T n).continuous z.1 z.2)
        ((hb' T m).continuous z.1 z.2)]
      exact tested_of_bound (hJ m hm n hn) φ hφ δ hδ hd z
  intro ε hε
  filter_upwards [he ε hε] with n hn
  exact entry_error hε hn

theorem model_convergence_global {F f c : ℝ → ℝ} {K : Negative.Field} (h : RealBump F f c)
    (hK : Remainder K) (hk : BoundedPartials K) (T : ℝ) {β : ℝ} (hb : 1 < β) (hb' : β < 4/3) :
    ModelConvergence (adjustedTruncation F f c K T) (adjustedLimit F f c K T) β := by
  apply ModelConvergence.of_negative (by linarith : β < 2) (entire_negative h hK hk T hb hb')
  · obtain ⟨B,hB,hb₁⟩ := hK.correction_bounds hk h
    obtain ⟨A,hA,hb₂⟩ := h.holder_Q hb hb' hB
    exact ⟨A,hA,fun n => hb₂ T n _ (hb₁ T n).1 (hb₁ T n).2⟩
  intro i
  cases i with
  | driver =>
    obtain ⟨C,hC,hb₁⟩ := field_bound h hb hb' .driver
    refine ⟨C,hC,fun n => ?_⟩
    simpa [realise, unit, adjustedTruncation, field] using tested_of_bound (hb₁ T n)
  | space =>
    obtain ⟨C,hC,hb₁⟩ := field_bound h hb hb' .space
    refine ⟨C,hC,fun n => ?_⟩
    simpa [realise, unit, adjustedTruncation, field, h.coordinate_distribution] using
      tested_of_bound (hb₁ T n)
  | product =>
    obtain ⟨C,hC,hb₁⟩ := hK.second_bound hk h hb hb'
    refine ⟨C,hC,fun n => ?_⟩
    simp_rw [realise_product_global h hK]
    exact tested_of_bound (hb₁ T n)

end GPAM.Six
