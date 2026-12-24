module

public import GPAM.Example
public import GPAM.KernelBounds

/-! The three negative symbols after subtracting a prescribed smooth
periodic kernel of bounded time support from the full heat potential. -/

@[expose] public section
noncomputable section

open Real Filter Set Topology
namespace GPAM.Negative

def adjustedProduct (F f c : ℝ → ℝ) (K : Field) (n : ℕ) (T : ℝ) : Field :=
  adjustedPotential F f K n T * truncNoise f n T - truncCounterterm c n T

def adjustedTruncation (F f c : ℝ → ℝ) (K : Field) (T : ℝ) (n : ℕ) : Data where
  noise := inducedDistribution (truncNoise f n T)
  spatial := xNoise f n T
  product := inducedDistribution (adjustedProduct F f c K n T)
  Q := adjustedPotential F f K n T

def adjustedLimit (F f c : ℝ → ℝ) (K : Field) (T : ℝ) : Data where
  noise := noiseDistribution f T
  spatial := xNoiseLimit f T
  product := limUnder atTop (fun n => inducedDistribution (adjustedProduct F f c K n T))
  Q := holderLimit (fun n => adjustedPotential F f K n T)

variable {F f c : ℝ → ℝ} {K : Field} {p : ℝ} (h : RealBump F f c) (hK : BandKernel K)
include h in
theorem adjustedProduct_eq (K : Field) (n : ℕ) (T : ℝ) :
    adjustedProduct F f c K n T = truncZ F f c n T +
      (adjustedPotential F f K n T - truncPotential F n T) * truncNoise f n T := by
  funext t x
  simp only [adjustedProduct, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, h.truncZ_eq]
  ring

include h hK

theorem adjustedProduct_continuous (n : ℕ) (T : ℝ) :
    Continuous (adjustedProduct F f c K n T).uncurry := by
  obtain ⟨_,_,hb⟩ := h.adjustedPotential_bounds hK
  rw [adjustedProduct_eq h]
  exact (h.smooth_truncZ n T).continuous.add
    ((hb T n).1.continuous.mul (h.smooth_truncNoise n T).continuous)

theorem adjustedProduct_tendsto (T : ℝ) :
    Tendsto (fun n => (adjustedTruncation F f c K T n).product) atTop
      (𝓝 (adjustedLimit F f c K T).product) := by
  let Y (n : ℕ) := adjustedPotential F f K n T - truncPotential F n T
  obtain ⟨C,hC,hc⟩ := h.truncation_bounds (p := 5/4) (by norm_num) (by norm_num)
  obtain ⟨B,hB,hb⟩ := h.adjustedPotential_bounds hK
  have he (ε : ℝ) (hε : 0 < ε) : ∃ J : ℕ, ∀ m ≥ J, ∀ n ≥ J,
      TestBound (truncNoise f n T - truncNoise f m T) (-(5/4)) ε := by
    obtain ⟨J,hJ⟩ := h.truncation_cauchy (p := 5/4) (by norm_num) (by norm_num) hε
    exact ⟨J, fun m hm n hn => (hJ T m hm n hn).1⟩
  have hy (ε : ℝ) (hε : 0 < ε) : ∃ J : ℕ, ∀ m ≥ J, ∀ n ≥ J,
      DerivativeBound (Y n - Y m) ε ∧ ∀ t x, |Y n t x - Y m t x| ≤ ε := by
    obtain ⟨J,hJ⟩ := h.adjustedPotential_cauchy hK hε
    exact ⟨J,hJ T⟩
  have hm := tendsto_inducedDistribution_mul (Y := Y) (g := fun n => truncNoise f n T)
    (fun n => (h.smooth_truncNoise n T).continuous) hC (fun n => (hc T n).1) he hB (hb T) hy
  apply tendsto_nhds_limUnder
  refine ⟨_, ((h.tendsto_distributions T).2.add hm).congr (fun n => ?_)⟩
  have hr : Continuous (Y n * truncNoise f n T).uncurry :=
    (hb T n).1.continuous.mul (h.smooth_truncNoise n T).continuous
  change _ = inducedDistribution (adjustedProduct F f c K n T)
  rw [adjustedProduct_eq h, inducedDistribution_add (h.smooth_truncZ n T).continuous hr]

theorem adjusted_tendsto (T : ℝ) (s y : ℝ) :
    Tendsto (fun n => adjustedPotential F f K n T s y) atTop
      (𝓝 ((adjustedLimit F f c K T).Q s y)) := by
  apply tendsto_holderLimit (a := 2 - 5/4)
  intro ε hε
  refine h.holder_Q_cauchy (T := T) (p := 5/4) (by norm_num) (by norm_num) ?_ hε
  intro η hη
  obtain ⟨J,hJ⟩ := h.adjustedPotential_cauchy hK hη
  exact ⟨J,hJ T⟩

theorem adjusted_realise (T : ℝ) (n : ℕ) (z : Point) :
    realise (adjustedTruncation F f c K T n) z (unit .product) =
      inducedDistribution (secondLevel f c n T (adjustedPotential F f K n T) z.1 z.2) := by
  have he : secondLevel f c n T (adjustedPotential F f K n T) z.1 z.2 =
      adjustedProduct F f c K n T - adjustedPotential F f K n T z.1 z.2 • truncNoise f n T := by
    funext t x
    simp only [adjustedProduct, secondLevel, Pi.sub_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hc := (h.smooth_truncNoise n T).continuous.const_smul (adjustedPotential F f K n T z.1 z.2)
  have he' : Continuous (adjustedPotential F f K n T z.1 z.2 • truncNoise f n T).uncurry := hc
  simp [realise, unit, adjustedTruncation, he,
    inducedDistribution_sub (adjustedProduct_continuous h hK n T) he', inducedDistribution_smul]

theorem adjusted_realise_tendsto (T : ℝ) (z : Point) (i : Basis) :
    Tendsto (fun n => realise (adjustedTruncation F f c K T n) z (unit i)) atTop
      (𝓝 (realise (adjustedLimit F f c K T) z (unit i))) := by
  cases i with
  | driver =>
    simpa [realise, unit, adjustedTruncation, adjustedLimit] using (h.tendsto_distributions T).1
  | space =>
    simpa [realise, unit, adjustedTruncation, adjustedLimit, xNoise] using
      (h.tendsto_xNoise T).sub ((h.tendsto_distributions T).1.const_smul z.2)
  | product =>
    simpa [realise, unit, adjustedTruncation, adjustedLimit] using
      (adjustedProduct_tendsto h hK T).sub
        ((adjusted_tendsto h hK T z.1 z.2).smul (h.tendsto_distributions T).1)

theorem adjusted_convergence (T : ℝ) (hp : 1 < p) (hp' : p < 4/3) :
    ConvergesTo (adjustedTruncation F f c K T) (adjustedLimit F f c K T) p := by
  obtain ⟨B,hB,hb⟩ := h.adjustedPotential_bounds hK
  obtain ⟨C,hC,hc⟩ := h.holder_Q hp hp' hB
  have hh : ParabolicHolder (adjustedLimit F f c K T).Q (2-p) C :=
    ParabolicHolder.of_tendsto (adjusted_tendsto h hK T)
      (Eventually.of_forall fun n => hc T n _ (hb T n).1 (hb T n).2)
  have he (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop, ParabolicHolder
      ((adjustedTruncation F f c K T n).Q - (adjustedLimit F f c K T).Q) (2-p) ε :=
    eventually_atTop.2 (h.adjusted_holder_limit hK T hp hp' hε)
  obtain ⟨A,hA,hb'⟩ := h.adjusted_second_bound hK hp hp'
  have hold := convergence h T hp hp'
  refine ⟨range_symbol hp hp', ⟨C,hC,hh⟩, he, ?_, ?_, adjusted_realise_tendsto h hK T,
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
        (adjusted_realise_tendsto h hK T z .product)).abs
      filter_upwards with n
      simp only [Function.comp_apply, adjusted_realise h hK]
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
          obtain ⟨L,hL⟩ := h.adjustedPotential_cauchy hK hη
          exact ⟨L,fun m hm n hn => (hL T m hm n hn).1⟩) ε hε
      filter_upwards [eventually_ge_atTop J] with n hn φ hφ δ hδ hd z
      have hv : Continuous (fun d : PlaneDistribution => d (φ.rescaled hφ hδ z.1 z.2)) :=
        continuous_eval_const _
      apply le_of_tendsto ((hv.tendsto _).comp
        (tendsto_const_nhds.sub (adjusted_realise_tendsto h hK T z .product))).abs
      filter_upwards [eventually_ge_atTop J] with m hm
      simp only [Function.comp_apply, adjusted_realise h hK]
      rw [← inducedDistribution_sub ((hb' T n).continuous z.1 z.2)
        ((hb' T m).continuous z.1 z.2)]
      exact tested_of_bound (hJ m hm n hn) φ hφ δ hδ hd z
  intro ε hε
  filter_upwards [he ε hε] with n hn
  exact entry_error hε hn

end GPAM.Negative
