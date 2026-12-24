module

public import GPAM.EntireGrowth

/-!
# Temperedness of the six symbols

All assertions concern the full cover, including tests which meet both
sides of the explosion time. The raw distributions and every vector of
the two sectors extend continuously to Mathlib's complex Schwartz space.
-/

@[expose] public section
noncomputable section

open Set Filter Topology MeasureTheory Real
namespace GPAM.Six
open Negative Schwartz

variable {F f c : ℝ → ℝ} {K ξ Q P : Field} {d : Data} {B : ℝ}

theorem BoundedPartials.of_band (h : BandKernel K) : BoundedPartials K :=
  fun q => (band_mixed h q).bounded

theorem BoundedPartials.zero : BoundedPartials (fun _ _ => 0) :=
  .of_band bandKernel_zero

structure TemperedModel (d : Data) : Prop where
  noise : Tempered d.noise
  spatial : Tempered d.spatial
  product : Tempered d.product
  forcing : ∀ z v, Tempered (realise d z v)
  solution : ∀ z v, Tempered (positive d z v)

theorem tempered_of_growth (hξ : Growth d.noise) (hx : Growth d.spatial)
    (hp : Growth d.product) (hc : Continuous d.Q.uncurry)
    (hB : 0 ≤ B) (hb : ∀ t x, |d.Q t x| ≤ B) : TemperedModel d :=
  ⟨hξ.tempered,hx.tempered,hp.tempered,fun z v => (forcing_growth hξ hx hp z v).tempered,
    fun z v => (solution_growth hc hB hb z v).tempered⟩

theorem tempered_limit (h : RealBump F f c) (hK : Remainder K) (hk : BoundedPartials K)
    (T : ℝ) : TemperedModel (adjustedLimit F f c K T) := by
  obtain ⟨B,hB,hb⟩ := (entire_negative h hK hk T (p := 5/4) (by norm_num) (by norm_num)).integrated
  have hn := noise_growth h T
  exact tempered_of_growth hn.1 hn.2 (product_growth h hK hk T)
    (smooth_window_global h hK T).continuous hB.le hb.bound

private theorem bounded_growth {u : Field} (hu : Continuous u.uncurry)
    (hB : 0 ≤ B) (hb : ∀ t x, |u t x| ≤ B) : Growth (inducedDistribution u) :=
  continuous_growth hu hB (fun _ hR t x _ => (hb t x).trans (le_mul_of_one_le_right hB hR))

private theorem bounded_coordinate {u : Field} (hu : Continuous u.uncurry)
    (hB : 0 ≤ B) (hb : ∀ t x, |u t x| ≤ B) :
    Growth (inducedDistribution (coordinate u 0 0)) := by
  refine continuous_growth (coordinate_continuous hu 0 0) hB (fun R _ t x hx => ?_)
  rw [coordinate,sub_zero,abs_mul,mul_comm B]
  exact mul_le_mul hx (hb _ _) (abs_nonneg _) ((abs_nonneg _).trans hx)

theorem tempered_truncation (h : RealBump F f c) (hK : Remainder K) (hk : BoundedPartials K)
    (T : ℝ) (n : ℕ) : TemperedModel (adjustedTruncation F f c K T n) := by
  have hs := smooth_model_global h hK T n
  obtain ⟨B,hB,hb⟩ := (model_convergence_global h hK hk T
    (β := 5/4) (by norm_num) (by norm_num)).approx_potential
  obtain ⟨A,hA,ha⟩ := hs.compact_fields.1.bounded
  obtain ⟨C,hC,hc⟩ := hs.compact_fields.2.bounded
  refine tempered_of_growth (bounded_growth hs.driver.continuous hA.le ha)
    (bounded_coordinate hs.driver.continuous hA.le ha) ?_ hs.potential.continuous hB.le (hb n).bound
  refine bounded_growth (product_continuous_global h hK n T) (show 0 ≤ B*A+C by positivity) ?_
  intro t x
  simp only [adjustedProduct,Pi.sub_apply,Pi.mul_apply]
  refine (abs_sub ..).trans (add_le_add ?_ (hc t x))
  rw [abs_mul]
  exact mul_le_mul ((hb n).bound t x) (ha _ _) (abs_nonneg _) hB.le

private theorem global_conv_bound (hk : BoundedPartials K) (hξ : BandKernel ξ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t x, |Osc.conv K ξ t x| ≤ B := by
  let strip := (univ : Set ℝ) ×ˢ Icc 0 (2 * π)
  obtain ⟨R,hR⟩ := hξ.band
  have hi : IntegrableOn ξ.uncurry strip := by
    refine IntegrableOn.of_inter_support (MeasurableSet.univ.prod measurableSet_Icc)
      ((hξ.smooth.continuous.continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc (s := Icc (-R) R) (t := Icc 0 (2 * π)))).mono_set
          (fun p hp => ⟨abs_le.mp (le_of_not_gt fun h => hp.2 ?_), hp.1.2⟩))
    exact congrFun (hR _ h) _
  obtain ⟨A,hA,ha⟩ := hk []
  refine ⟨∫ p in strip, A * |ξ.uncurry p|, by positivity, fun t x => ?_⟩
  rw [← norm_eq_abs]
  refine norm_integral_le_of_norm_le (hi.abs.const_mul A) (ae_of_all _ fun p => ?_)
  rw [norm_eq_abs,abs_mul]
  exact mul_le_mul_of_nonneg_right (ha _ _) (abs_nonneg _)

private theorem full_potential_bound (hξ : BandKernel ξ) (b : ℝ)
    (hz : ∀ t ≤ b, ∀ x, P t x = 0 ∧ ξ t x = 0)
    (hh : ∀ t : ℝ, 0 ≤ t → ∀ x, (P (b+t) x : ℂ) =
      ∫ s in (0:ℝ)..t, heatAverage (t-s) (fun y => (ξ (b+s) y : ℂ)) x) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t x, |P t x| ≤ B := by
  obtain ⟨R,hR⟩ := hξ.band
  obtain ⟨A,hA,ha⟩ := hξ.bounded
  let I := Icc (-R-b) (R-b)
  let m := I.indicator (fun _ => A)
  have hi : Integrable m := (integrable_indicator_iff measurableSet_Icc).mpr
    (integrableOn_const isCompact_Icc.measure_lt_top.ne)
  have hm (s : ℝ) : 0 ≤ m s := indicator_nonneg (fun _ _ => hA.le) _
  have hn : 0 ≤ ∫ s, m s := integral_nonneg hm
  refine ⟨_,hn,fun t x => ?_⟩
  rcases le_or_gt t b with ht|ht
  · rw [(hz t ht x).1,abs_zero]
    exact hn
  let r := t-b
  have hr : 0 ≤ r := sub_nonneg.mpr ht.le
  rw [← norm_eq_abs, ← Complex.norm_real,
    show t = b+r from (add_sub_cancel ..).symm,hh r hr,intervalIntegral.integral_of_le hr]
  refine (norm_integral_le_of_norm_le (hi.integrableOn (s := Ioc 0 r))
    (ae_of_all _ fun s => ?_)).trans (setIntegral_le_integral hi (.of_forall hm))
  by_cases hs : s ∈ I
  · rw [show m s = A from indicator_of_mem hs _]
    refine (norm_integral_le_of_norm_le (density_integrable.mul_const A)
      (ae_of_all _ fun z => ?_)).trans_eq ?_
    · rw [norm_density_smul,Complex.norm_real]
      exact mul_le_mul_of_nonneg_left (ha _ _) (density_pos _).le
    rw [integral_mul_const,density_mass,one_mul]
  have h : R < |b+s| := lt_of_not_ge (fun h => hs (by
    obtain ⟨hl,hu⟩ := abs_le.mp h
    exact ⟨by linarith,by linarith⟩))
  simpa [heatAverage,hR _ h] using hm s

theorem CanonicalLift.bounded_potential (h : CanonicalLift K ξ d) (hk : BoundedPartials K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t x, |d.Q t x| ≤ B := by
  obtain ⟨P,b,_,_,hz,_,hh,he⟩ := h.integration
  obtain ⟨A,hA,ha⟩ := full_potential_bound h.smooth b hz hh
  obtain ⟨C,hC,hc⟩ := global_conv_bound hk h.smooth
  refine ⟨A+C,add_nonneg hA hC,fun t x => ?_⟩
  rw [he,Pi.sub_apply,Pi.sub_apply]
  exact (abs_sub ..).trans (add_le_add (ha _ _) (hc _ _))

/-- The subtracted constant is global and need not be compactly supported. -/
theorem CanonicalLift.tempered (h : CanonicalLift K ξ d) (hk : BoundedPartials K)
    (κ : ℝ) : TemperedModel (renorm κ d) := by
  obtain ⟨B,hB,hb⟩ := h.bounded_potential hk
  obtain ⟨A,hA,ha⟩ := h.smooth.bounded
  have hc := h.smooth.smooth.continuous
  have hp := h.potential.continuous
  have hq : Growth (inducedDistribution (d.Q * ξ)) := by
    refine bounded_growth (u := d.Q * ξ) (hp.mul hc) (show 0 ≤ B*A by positivity) (fun t x => ?_)
    rw [Pi.mul_apply,Pi.mul_apply,abs_mul]
    exact mul_le_mul (hb _ _) (ha _ _) (abs_nonneg _) hB
  have hκ : Growth (inducedDistribution (fun _ _ => κ)) :=
    bounded_growth (u := fun _ _ => κ) continuous_const (abs_nonneg κ) (fun _ _ => le_rfl)
  rw [h.lift]
  exact tempered_of_growth (bounded_growth hc hA.le ha) (bounded_coordinate hc hA.le ha)
    (hq.sub hκ) hp hB hb

end GPAM.Six
