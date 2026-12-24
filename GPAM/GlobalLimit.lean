module

public import GPAM.LocalKernel

/-!
# The limiting model with a global smooth remainder

The driver and its spatial primitive have bounded time support. Cutting
the kernel off at sufficiently large positive lags preserves the full
forcing distributions and the potential up to any fixed observation time.
-/

@[expose] public section
noncomputable section

open Real Set Filter Topology MeasureTheory
open scoped ContDiff

namespace GPAM.Six
open Negative

variable {F f c : ℝ → ℝ} {K L : Field} {S T : ℝ}

private theorem conv_eq_below (he : ∀ t ≤ S-T+(log 2)⁻¹, L t = K t)
    (u : Field) {t : ℝ} (ht : t ≤ S) : kernelConv K u T t = kernelConv L u T t := by
  refine funext fun x => setIntegral_congr_fun compact_sourceBand.measurableSet fun p hp => ?_
  rw [he _ (by linarith [hp.1.1])]

/-- At each truncation the adjusted potentials need only agree where the driver
is supported in order to give equal products on the whole plane. -/
theorem limit_sameBelow (F f c : ℝ → ℝ) (hS : T ≤ S)
    (he : ∀ t ≤ S-T+(log 2)⁻¹, L t = K t) :
    SameBelow S (adjustedLimit F f c K T) (adjustedLimit F f c L T) := by
  have hq (n : ℕ) (t : ℝ) (ht : t ≤ S) :
      adjustedPotential F f K n T t = adjustedPotential F f L n T t := by
    simp only [adjustedPotential, Pi.sub_apply, conv_eq_below he _ ht]
  have hp (n : ℕ) : adjustedProduct F f c K n T = adjustedProduct F f c L n T := by
    funext t x
    rcases le_or_gt t S with ht|ht
    · simp only [adjustedProduct, Pi.sub_apply, Pi.mul_apply, hq n t ht]
    · simp [adjustedProduct, truncNoise_of_le _ _ (hS.trans ht.le)]
  exact ⟨rfl, rfl, by simp only [adjustedLimit, hp], fun t ht => funext fun x => by
    simp only [adjustedLimit, holderLimit, hq _ t ht]⟩

private theorem local_agreement (hK : Remainder K) (hS : T ≤ S) (F f c : ℝ → ℝ) :
    ∃ L, BandKernel L ∧ (∀ t < 0, L t = 0) ∧ (∀ t ≤ S-T+(log 2)⁻¹, L t = K t) ∧
      SameBelow S (adjustedLimit F f c K T) (adjustedLimit F f c L T) :=
  (hK.cut (S-T+(log 2)⁻¹)).imp fun _ ⟨hL,hc,he⟩ =>
    ⟨hL,hc,he,limit_sameBelow F f c hS he⟩

private theorem continuous_global (h : RealBump F f c) (hK : Remainder K) (T : ℝ) :
    Continuous (adjustedLimit F f c K T).Q.uncurry := by
  refine continuous_iff_continuousAt.mpr fun p => ?_
  obtain ⟨L,hL,hc,_,he⟩ := local_agreement hK (le_max_left T (p.1 + 1)) F f c
  refine (smooth_window h hL hc T).continuous.continuousAt.congr ?_
  filter_upwards [continuous_fst.continuousAt.eventually (gt_mem_nhds (lt_add_one p.1))]
    with q hq
  exact congrFun (he.potential _ (hq.le.trans (le_max_right ..))).symm q.2

theorem smooth_window_global (h : RealBump F f c) (hK : Remainder K) (T : ℝ) :
    SmoothWindow (adjustedLimit F f c K T) (noise f T) (counterterm c T) T := by
  obtain ⟨L,hL,hc,_,he⟩ := local_agreement hK (le_refl T) F f c
  have hw := smooth_window h hL hc T
  refine ⟨hw.driver, hw.subtraction, hw.potential.congr (fun p hp =>
    congrFun (he.potential _ (le_of_lt hp)) p.2), continuous_global h hK T,
    fun z hz i φ hφ => ?_⟩
  convert hw.columns z hz i φ hφ using 1
  · simp only [realise, he.noise, he.spatial, he.product, he.potential _ hz.le]
  refine integral_congr_ae (ae_of_all _ fun t => integral_congr_ae (ae_of_all _ fun x => ?_))
  by_cases hs : (t,x) ∈ tsupport φ
  · have ht : t < T := hφ hs
    cases i <;> simp only [columnValue, he.potential _ ht.le, he.potential _ hz.le]
  · simp only [image_eq_zero_of_notMem_tsupport hs, mul_zero]

/-- The spatial derivatives on the kernel use only the very same time lags. -/
theorem adjustedLimit_eq_global (h : RealBump F f c) (hK : Remainder K) (T : ℝ) :
    (adjustedLimit F f c K T).Q = holderLimit (fun n => heatPotential F n T) +
      kernelConv (kernelDx (kernelDx K)) (spatialPotential F T) T := by
  funext t
  obtain ⟨L,hL,_,he,ha⟩ := local_agreement hK (le_max_left T t) F f c
  have hd : ∀ s ≤ max T t-T+(log 2)⁻¹, kernelDx (kernelDx L) s = kernelDx (kernelDx K) s :=
    fun s hs => by simp only [kernelDx, he s hs]
  rw [ha.potential _ (le_max_right ..), h.adjustedLimit_eq hL T, Pi.add_apply, Pi.add_apply,
    conv_eq_below hd _ (le_max_right ..)]

theorem admissible_global (h : RealBump F f c) (hK : Remainder K) (T : ℝ) :
    Admissible (adjustedLimit F f c K T) K T := by
  obtain ⟨_,_,hp⟩ := h.heat_limit_holder (p := 5/4) (by norm_num) (by norm_num)
  obtain ⟨b,_,hb⟩ := heatPotential_zero F T
  refine ⟨identities _ (continuous_global h hK T), fun z => by simp [realise, unit],
    coordinate_identity h K T, holderLimit (fun n => heatPotential F n T), spatialPotential F T,
    continuous_potential (by norm_num : (0:ℝ) < 2-5/4) (hp T), h.continuous_spatialPotential T,
    fun t => ?_, ⟨b, fun t ht x => tendsto_nhds_unique (h.tendsto_heatPotential T t x)
      (tendsto_const_nhds.congr fun n => (hb t ht n x).symm)⟩,
    fun _ ht => h.spatialPotential_outside_band ht, h.weak_heat_limit T,
    h.noise_eq_neg_dxx T, adjustedLimit_eq_global h hK T⟩
  rw [← h.holderLimit_spatialPotential]
  exact ⟨fun x => by simp only [holderLimit, heatPotential_periodic F _ T t x],
    fun x => by simp only [holderLimit, truncPotential_periodic F _ T t x]⟩

theorem periodic_global (h : RealBump F f c) (hK : Remainder K) (T : ℝ) :
    PeriodicModel (adjustedLimit F f c K T) := by
  let d := adjustedLimit F f c K T
  have hp (t : ℝ) : Function.Periodic (d.Q t) (2*π) := fun x => by
    simp only [d, adjustedLimit, holderLimit, adjustedPotential_periodic hK.periodic F f _ T t x]
  refine ⟨hp, translate_periodic hp, fun z i φ => ?_, fun z i φ => ?_⟩
  · let u (w : Point) := Function.curry (evaluate d w (unit i))
    have hu (w : Point) : Continuous (u w).uncurry :=
      evaluate_continuous (continuous_global h hK T) w (unit i)
    have he (t x : ℝ) : u (shift z) t (x + 2 * π) = u z t x :=
      congrArg (fun L : Negative.Vector →ₗ[ℝ] Negative.Vector => (L (unit i)).1)
        (translate_periodic hp (t,x) z)
    change inducedDistribution (u z) _ = inducedDistribution (u (shift z)) _
    rw [inducedDistribution_apply (hu z), inducedDistribution_apply (hu (shift z))]
    exact integral_congr_ae (ae_of_all _ fun t => by
      simpa only [he, PlaneTest.translateSpace_apply] using
        integral_add_right_eq_self (fun x => u (shift z) t x * φ (t,x)) (2 * π))
  obtain ⟨L,hL,_,_,he⟩ := local_agreement hK (le_max_left T z.1) F f c
  simpa only [realise, shift, he.noise, he.spatial, he.product, he.potential _ (le_max_right ..)]
    using (periodic_model h hL T).1.forcing z i φ

end GPAM.Six
