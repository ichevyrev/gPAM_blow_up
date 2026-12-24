module

public import GPAM.EntireBounds
public import GPAM.StripConvergence

/-!
# Smooth truncations with a single prescribed remainder

The product distributions are supported on the source band. For a fixed
base point we can thus compare the forcing columns on arbitrary compact
tests using a single auxiliary compact-time remainder.
-/

@[expose] public section
noncomputable section

open Real Set Filter Topology MeasureTheory
open scoped ContDiff
namespace GPAM.Six
open Negative

variable {F f c : ℝ → ℝ} {K L : Field} {S T β : ℝ}

theorem truncation_sameBelow (F f c : ℝ → ℝ) (hS : T ≤ S)
    (he : ∀ t ≤ S-T+(log 2)⁻¹, L t = K t) (n : ℕ) :
    SameBelow S (adjustedTruncation F f c K T n) (adjustedTruncation F f c L T n) := by
  have hq (t : ℝ) (ht : t ≤ S) :
      adjustedPotential F f K n T t = adjustedPotential F f L n T t := by
    have hh (u : Field) : kernelConv K u T t = kernelConv L u T t := by
      refine funext fun x => setIntegral_congr_fun compact_sourceBand.measurableSet fun p hp => ?_
      rw [he _ (by linarith [hp.1.1])]
    simp only [adjustedPotential, Pi.sub_apply, hh]
  have hp : adjustedProduct F f c K n T = adjustedProduct F f c L n T := by
    funext t x
    rcases le_or_gt t S with ht|ht
    · simp only [adjustedProduct, Pi.sub_apply, Pi.mul_apply, hq t ht]
    · simp [adjustedProduct, truncNoise_of_le _ _ (hS.trans ht.le)]
  exact ⟨rfl, rfl, congrArg inducedDistribution hp, hq⟩

theorem product_continuous_global (h : RealBump F f c) (hK : Remainder K) (n : ℕ) (T : ℝ) :
    Continuous (adjustedProduct F f c K n T).uncurry :=
  (((h.smooth_heatPotential n T).continuous.sub
    (continuous_kernelConv hK.smooth.continuous (h.smooth_truncNoise n T).continuous T)).mul
      (h.smooth_truncNoise n T).continuous).sub (h.smooth_truncCounterterm n T).continuous

theorem realise_product_global (h : RealBump F f c) (hK : Remainder K)
    (T : ℝ) (n : ℕ) (z : Point) :
    realise (adjustedTruncation F f c K T n) z (unit .product) =
      inducedDistribution (secondLevel f c n T (adjustedPotential F f K n T) z.1 z.2) := by
  have he : secondLevel f c n T (adjustedPotential F f K n T) z.1 z.2 =
      adjustedProduct F f c K n T - adjustedPotential F f K n T z.1 z.2 • truncNoise f n T := by
    funext t x
    simp only [adjustedProduct,secondLevel,Pi.sub_apply,Pi.mul_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have hc : Continuous (adjustedPotential F f K n T z.1 z.2 • truncNoise f n T).uncurry :=
    (h.smooth_truncNoise n T).continuous.const_smul (adjustedPotential F f K n T z.1 z.2)
  simp [realise, unit, adjustedTruncation, he,
    inducedDistribution_sub (product_continuous_global h hK n T) hc, inducedDistribution_smul]

theorem smooth_model_global (h : RealBump F f c) (hK : Remainder K) (T : ℝ) (n : ℕ) :
    SmoothModel (adjustedTruncation F f c K T n) (truncNoise f n T)
      (truncCounterterm c n T) K T := by
  obtain ⟨b,_,hzero⟩ := heatPotential_zero F T
  have hp : ContDiff ℝ ∞ (adjustedPotential F f K n T).uncurry :=
    (h.smooth_heatPotential n T).sub
      (smooth_kernelConv hK.smooth (h.smooth_truncNoise n T).continuous T)
  refine ⟨h.smooth_truncNoise n T,h.smooth_truncCounterterm n T,hp,
    fun t => ⟨truncNoise_periodic _ _ _ _,truncCounterterm_periodic _ _ _ _,
      adjustedPotential_periodic hK.periodic _ _ _ _ _⟩, ?_,
    ⟨heatPotential F n T,h.smooth_heatPotential n T,heatPotential_periodic F n T,
      ⟨b,fun t ht => hzero t ht n⟩, h.heatPotential_eq n T,rfl⟩, ?_⟩
  · intro t ht x
    have e := truncations_outside_band F f c n ht x
    exact ⟨e.1,e.2.2.1⟩
  intro z i
  cases i with
  | driver => simp [columnValue,realise,unit,adjustedTruncation]
  | space => simp [columnValue,realise,unit,adjustedTruncation,h.coordinate_distribution]
  | product => exact realise_product_global h hK T n z

theorem truncation_tendsto_product (h : RealBump F f c) (hK : Remainder K) (T : ℝ) :
    Tendsto (fun n => (adjustedTruncation F f c K T n).product) atTop
      (𝓝 (adjustedLimit F f c K T).product) := by
  obtain ⟨L,hL,_,hl⟩ := hK.cut (T-T+(log 2)⁻¹)
  have he := truncation_sameBelow F f c le_rfl hl
  simp_rw [(limit_sameBelow F f c le_rfl hl).product, (he _).product]
  exact adjustedProduct_tendsto h hL T

theorem truncation_tendsto_forcing (h : RealBump F f c) (hK : Remainder K) (T : ℝ)
    (z : Point) (i : Basis) :
    Tendsto (fun n => realise (adjustedTruncation F f c K T n) z (unit i)) atTop
      (𝓝 (realise (adjustedLimit F f c K T) z (unit i))) := by
  obtain ⟨L,hL,_,hl⟩ := hK.cut (max T z.1-T+(log 2)⁻¹)
  have he := truncation_sameBelow F f c (le_max_left ..) hl
  have hz : z.1 ≤ max T z.1 := le_max_right ..
  simp_rw [(limit_sameBelow F f c (le_max_left ..) hl).realise_eq hz i,
    (he _).realise_eq hz i]
  exact adjusted_realise_tendsto h hL T z i

theorem truncation_strips (h : RealBump F f c) (hK : Remainder K) (T : ℝ)
    (hb : 1 < β) (hb' : β < 4/3) :
    StripConvergence (adjustedTruncation F f c K T) (adjustedLimit F f c K T) β := by
  have hc (n : ℕ) := (smooth_model_global h hK T n).potential.continuous
  refine strip_convergence (by linarith) hc (smooth_window_global h hK T).continuous ?_
  intro R ε he
  let S := max T (R+1)
  obtain ⟨L,hL,_,hl⟩ := hK.cut (S-T+(log 2)⁻¹)
  have ht : T ≤ S := le_max_left ..
  have hconv := model_convergence h hL T hb hb'
  obtain ⟨_,_,hq⟩ := hconv.negative.integrated
  filter_upwards [hconv.close R he] with n hn
  exact ⟨S, le_max_right ..,_,_,truncation_sameBelow F f c ht hl n,limit_sameBelow F f c ht hl,
    (h.smooth_adjustedPotential hL n T).continuous,continuous_potential (by linarith) hq, hn⟩

end GPAM.Six
