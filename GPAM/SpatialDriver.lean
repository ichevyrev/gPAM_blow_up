module

public import GPAM.TimeRegularDrivers
public import GPAM.TimeSlicing
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-! Spatial regularity of the actual distribution, including at the terminal
time. Use the sup norm on the normalized spatial tests as in §3. -/

@[expose] public section
noncomputable section

open Real Set Filter Topology MeasureTheory
open scoped ContDiff
namespace GPAM
open Negative TimeRegular

/-- A strongly measurable, essentially bounded curve of spatial test
values. All coordinates represent the specified field simultaneously. -/
def SpatialLinfty (u : Field) (σ : ℝ) : Prop :=
  ∃ V : ℝ → lp (fun _ : Test => ℝ) ⊤, MemLp V ⊤ volume ∧
    ∀ t i, V t i = tested σ u t i

theorem spatialLinfty_of_smooth {u : Field} {a b B : ℝ} (hab : a ≤ b)
    (hs : Smooth (tested b u)) (hB : 0 < B) (hb : SpatialBound u a B) :
    SpatialLinfty u a := by
  obtain ⟨U,hU,hu⟩ := hs
  let w (i : Test) := i.2.1.val ^ (b-a)
  have hw (i : Test) : ‖w i‖ ≤ 1 := by
    rw [norm_eq_abs,abs_of_pos (rpow_pos_of_pos i.2.1.property.1 _)]
    exact rpow_le_one i.2.1.property.1.le i.2.1.property.2 (sub_nonneg.mpr hab)
  let W : lp (fun _ : Test => ℝ) ⊤ :=
    ⟨w,memℓp_infty ⟨1,by rintro _ ⟨i,rfl⟩; exact hw i⟩⟩
  let V := fun t => U t * W
  have he (t : ℝ) (i : Test) : V t i = tested a u t i := by
    change U t i * w i = _
    rw [hu, tested, tested]
    have hd := i.2.1.property.1
    unfold w
    rw [rpow_sub hd]
    have := rpow_pos_of_pos hd b
    field_simp
  have hc : Continuous V := hU.continuous.mul continuous_const
  refine ⟨V,memLp_top_of_bound hc.aestronglyMeasurable B (.of_forall fun t =>
    lp.norm_le_of_forall_le hB.le fun i => ?_),he⟩
  rw [he, tested, norm_eq_abs, abs_div, abs_of_pos (rpow_pos_of_pos i.2.1.property.1 _)]
  exact (div_le_iff₀ (rpow_pos_of_pos i.2.1.property.1 _)).mpr
    (hb t _ i.1.property _ i.2.1.property.1 i.2.1.property.2 _)

/-- The time support and the identification with ξ are statements about
one representative, including the slice at T. No joint L¹ claim is made. -/
structure SpatialDriver (ξ : PlaneDistribution) (u : Field) (T : ℝ) : Prop where
  periodic : ∀ t, Function.Periodic (u t) (2*π)
  smooth : ContDiffOn ℝ ∞ u.uncurry {p | p.1 < T}
  support : ∃ I : Set ℝ, IsCompact I ∧ ∀ t ∉ I, u t = 0
  after : ∀ t ≥ T, u t = 0
  represents : ∀ φ : PlaneTest,
    Integrable (fun t => ∫ x, u t x * φ (t,x)) ∧ ξ φ = ∫ t, ∫ x, u t x * φ (t,x)
  regular : ∀ ε : ℝ, 0 < ε → SpatialLinfty u (-1-ε) ∧
    ∃ B : ℝ, 0 < B ∧ SpatialBound u (-1-ε) B
  endpoint : ∀ B : ℝ, ¬ (∀ᵐ t : ℝ, ∀ φ : ℝ → ℝ, UnitSlice φ →
    ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ y, |spatialPair (u t) φ δ y| ≤ B * δ ^ (-1 : ℝ))

namespace RealBump
variable {F f c : ℝ → ℝ} (h : RealBump F f c)
include h

theorem noise_slices (T : ℝ) (φ : PlaneTestTwo) :
    Integrable (fun t => ∫ x, noise f T t x * φ (t,x)) ∧
    orderTwo (spatialPotential F T) φ = ∫ t, ∫ x, noise f T t x * φ (t,x) := by
  let W := spatialPotential F T
  have hc := h.continuous_spatialPotential T
  have hi : Integrable (fun p : Point => W.uncurry p * φ.dxx p) (volume.prod volume) :=
    (hc.mul φ.dxx.continuous).integrable_of_hasCompactSupport φ.dxx.hasCompactSupport.mul_left
  have he (t : ℝ) : (∫ x, noise f T t x * φ (t,x)) = -(∫ x, W t x * φ.dxx (t,x)) := by
    obtain ⟨n,hx,hw,_⟩ := (h.stable_slice T t).exists
    unfold W
    simp_rw [← hx,← hw,PlaneTestTwo.dxx_apply]
    have hF : ContDiff ℝ ∞ (truncPotential F n T t) :=
      (h.smooth_truncPotential n T).comp (contDiff_const.prodMk contDiff_id)
    have hφ : ContDiff ℝ 2 (φ.slice t) := (φ.slice t).contDiff
    simpa only [one_pow,one_mul] using! integral_neg_deriv_deriv_dilate hF
      (h.truncNoise_eq n T t) hφ (φ.slice t).hasCompactSupport 1
  constructor
  · simp_rw [he]
    exact hi.integral_prod_left.neg
  rw [orderTwo_apply hc]
  simp only [he,integral_neg,PlaneTestTwo.dxx_apply,spatialAction,W]

theorem spatial_driver (T : ℝ) : SpatialDriver (noiseDistribution f T) (noise f T) T := by
  have hc (t : ℝ) : Continuous (noise f T t) := by
    obtain ⟨n,hx,_⟩ := (h.stable_slice T t).exists
    rw [← hx]
    exact (h.smooth_truncNoise n T).continuous.comp (continuous_const.prodMk continuous_id)
  refine ⟨?_,?_,?_,fun t ht => (zero_after ht f c).1,?_,?_,?_⟩
  · intro t
    obtain ⟨n,hx,_⟩ := (h.stable_slice T t).exists
    rw [← hx]
    exact truncNoise_periodic _ _ _ _
  · intro p hp
    obtain ⟨n,hn⟩ := (h.truncations_local hp).exists
    exact ((h.smooth_truncNoise n T).contDiffAt.congr_of_eventuallyEq
      (hn.mono fun _ he => he.1.symm)).contDiffWithinAt
  · refine ⟨Icc (T-(log 2)⁻¹) T,isCompact_Icc,fun t ht => ?_⟩
    obtain ⟨n,hx,_⟩ := (h.stable_slice T t).exists
    rw [← hx]
    have hi : t-T ∉ Icc (-(log 2)⁻¹) 0 :=
      fun hi => ht ⟨by linarith [hi.1],by linarith [hi.2]⟩
    exact funext fun x => (truncations_outside_band F f c n hi x).1
  · intro φ
    simpa only [h.orderTwo_agrees,PlaneTestTwo.ofSmooth_apply] using
      h.noise_slices T (PlaneTestTwo.ofSmooth φ)
  · intro ε he
    obtain ⟨B,hB,hb⟩ := h.spatial_noise T he
    let p := min (5/4 : ℝ) (1+ε)
    have hp : 1 < p := lt_min (by norm_num) (by linarith)
    have hp' : p < 4/3 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    exact ⟨spatialLinfty_of_smooth (by linarith [show p ≤ 1+ε from min_le_right _ _])
      (TimeRegular.noise_smooth h T hp hp') hB hb,B,hB,hb⟩
  · intro B hb
    exact h.no_orderTwo_endpoint (h.orderTwo_agrees T) (2*B)
      (TimeSlicing.testedTwo_of_field hc hb fun φ => (h.noise_slices T φ).2)

end RealBump
end GPAM
