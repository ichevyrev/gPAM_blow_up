module

public import GPAM.SpatialProposition
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# The uncentred product in Proposition 4.1

The product converges uniformly in time in the spatial test norm. On the
cover its distribution is given by integrating spatial slices, including
for tests that cross the terminal time.
-/

@[expose] public section
noncomputable section

open Real Set Filter Topology MeasureTheory
namespace GPAM.Six
open Negative TimeRegular

variable {F f c : ℝ → ℝ} {K : Field} {T β : ℝ}

/-- The representative E + Y ξ, where Y = Q - W. -/
def productField (F f c : ℝ → ℝ) (K : Field) (T : ℝ) : Field :=
  (spatialPotential F T * noise f T - counterterm c T) +
    ((adjustedLimit F f c K T).Q - spatialPotential F T) * noise f T

structure SpatialProduct (F f c : ℝ → ℝ) (K : Field) (T β : ℝ) : Prop where
  regular : SpatialLinfty (productField F f c K T) (-β)
  convergence : ∀ ε : ℝ, 0 < ε → ∃ J : ℕ, ∀ n ≥ J,
    SpatialBound (adjustedProduct F f c K n T - productField F f c K T) (-β) ε
  represents : ∀ φ : PlaneTest,
    Integrable (fun t => ∫ x, productField F f c K T t x * φ (t, x)) ∧
    (adjustedLimit F f c K T).product φ = ∫ t, ∫ x, productField F f c K T t x * φ (t, x)
  centered : ∀ z : Point, ∀ φ : PlaneTest, let d := adjustedLimit F f c K T
    realise d z (unit .product) φ =
      ∫ t, ∫ x, (productField F f c K T t x - d.Q z.1 z.2 * noise f T t x) * φ (t, x)

section

variable {u v : Field} {a B C : ℝ}

private theorem lower_bound (hu : SpatialBound u (2 - 2 * β) B) (hB : 0 < B) (hb : β < 4 / 3) :
    SpatialBound u (-β) B :=
  fun t φ hφ δ hd h₁ y => (hu t φ hφ δ hd h₁ y).trans
    (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_ge hd h₁ (by linarith)) hB.le)

/-- Sum two spatial testing bounds at the same regularity. -/
theorem spatial_add_bound (hu : SpatialBound u a B) (hv : SpatialBound v a C)
    (hc : Continuous u.uncurry) (hd : Continuous v.uncurry) :
    SpatialBound (u + v) a (B + C) := by
  intro t φ hφ δ hδ h₁ y
  have he := spatialPair_sub hc (show Continuous (-v).uncurry from hd.neg) hφ hδ t y
  rw [sub_neg_eq_add] at he
  rw [he, add_mul]
  exact (abs_sub ..).trans (add_le_add (hu t φ hφ δ hδ h₁ y) (hv.neg t φ hφ δ hδ h₁ y))

/-- The spatial multiplier estimate from Proposition 4.1. Split off
the value of the multiplier at the centre, then use the full scale gain
on its increment. -/
theorem spatial_multiplier (hu : SpatialBound u (-β) C) (hc : Continuous u.uncurry)
    (hv : DerivativeBound v B) (h : ∀ t x, |v t x| ≤ B) (hB : 0 < B) (hC : 0 < C) :
    SpatialBound (v * u) (-β) (9 * B * C) := by
  intro t φ hφ δ hδ h₁ y
  have he := spatialPair_sub (show Continuous (v * u).uncurry from hv.continuous.mul hc)
    (show Continuous (v t y • u).uncurry from hc.const_smul (v t y)) hφ hδ t y
  have hi := spatial_increment_sharp hu hv hB t hφ hδ h₁ y
  have hsub : ((v * u - v t y • u) t) = fun x => (v t x - v t y) * u t x :=
    funext fun _ => (sub_mul ..).symm
  rw [hsub] at he
  rw [he] at hi
  have hs : spatialPair ((v t y • u) t) φ δ y = v t y * spatialPair (u t) φ δ y := by
    simp only [spatialPair, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]
  rw [hs] at hi
  calc
    _ ≤ |spatialPair ((v * u) t) φ δ y - v t y * spatialPair (u t) φ δ y| +
        |v t y * spatialPair (u t) φ δ y| := by
      simpa only [sub_add_cancel] using abs_add_le
        (spatialPair ((v * u) t) φ δ y - v t y * spatialPair (u t) φ δ y)
        (v t y * spatialPair (u t) φ δ y)
    _ ≤ 8 * B * C * δ ^ (-β) + B * (C * δ ^ (-β)) :=
      add_le_add (hi.trans (mul_le_mul_of_nonneg_left
        (rpow_le_rpow_of_exponent_ge hδ h₁ (by linarith)) (by positivity)))
        ((abs_mul ..).le.trans (mul_le_mul (h t y) (hu t φ hφ δ hδ h₁ y) (abs_nonneg _) hB.le))
    _ = _ := by ring

variable (h : RealBump F f c) (hK : Remainder K) (hk : BoundedPartials K)
include h hK hk

theorem product_spatial_bounds (hb : 1 < β) (hb' : β < 4 / 3) :
    ∃ C : ℝ, 0 < C ∧ ∀ T n, SpatialBound (adjustedProduct F f c K n T) (-β) C := by
  obtain ⟨A, hA, hξ⟩ := h.spatial_bounds hb hb'
  obtain ⟨B, hB, hY⟩ := hK.correction_bounds hk h
  refine ⟨A + 9 * B * A, by positivity, fun T n => ?_⟩
  rw [adjustedProduct_eq h]
  have hx := (h.smooth_truncNoise n T).continuous
  exact spatial_add_bound (lower_bound (hξ T n).2 hA hb')
    (spatial_multiplier (hξ T n).1 hx (hY T n).1 (hY T n).2 hB hA)
    (h.smooth_truncZ n T).continuous ((hY T n).1.continuous.mul hx)

omit hk in
theorem product_stable_slice (T t : ℝ) :
    ∀ᶠ n in atTop, adjustedProduct F f c K n T t = productField F f c K T t := by
  rcases lt_or_ge t T with ht | ht
  · filter_upwards [h.stable_slice T t, stable_fields_global h hK ht] with n hn hm
    have hq : adjustedPotential F f K n T t = (adjustedLimit F f c K T).Q t :=
      (hm t le_rfl).2.2
    simp only [adjustedProduct_eq h, productField, Pi.add_apply, Pi.mul_apply, Pi.sub_apply,
      hn.1, hn.2.1, hn.2.2, hq]
  apply Eventually.of_forall
  intro n
  obtain ⟨hx, hc⟩ := RealBump.zero_after ht f c
  funext x
  simp [adjustedProduct, productField, hx, hc, truncNoise_of_le _ _ ht,
    truncCounterterm_of_le _ _ ht]

/-- The convergence cutoff works simultaneously for every terminal time. -/
theorem product_spatial_convergence (hb : 1 < β) (hb' : β < 4 / 3) (ε : ℝ) (hε : 0 < ε) :
    ∃ J : ℕ, ∀ T, ∀ n ≥ J,
      SpatialBound (adjustedProduct F f c K n T - productField F f c K T) (-β) ε := by
  obtain ⟨A, hA, hξ⟩ := h.spatial_bounds hb hb'
  obtain ⟨B, hB, hY⟩ := hK.correction_bounds hk h
  let L := 1 + 9 * B + 9 * A
  have hL : 0 < L := by unfold L; positivity
  let η := ε / L
  have hη : 0 < η := div_pos hε hL
  obtain ⟨I, hi⟩ := h.spatial_cauchy hb hb' hη
  obtain ⟨J, hj⟩ := hK.correction_cauchy hk h hη
  refine ⟨max I J, fun T n hn t φ hφ δ hδ h₁ y => ?_⟩
  obtain ⟨m, hm, hs⟩ := ((eventually_ge_atTop (max I J)).and (product_stable_slice h hK T t)).exists
  obtain ⟨hmI, hmJ⟩ := max_le_iff.mp hm
  obtain ⟨hnI, hnJ⟩ := max_le_iff.mp hn
  let Y (j : ℕ) := adjustedPotential F f K j T - truncPotential F j T
  have he : adjustedProduct F f c K n T - adjustedProduct F f c K m T =
      (truncZ F f c n T - truncZ F f c m T) +
      (Y n * (truncNoise f n T - truncNoise f m T) + (Y n - Y m) * truncNoise f m T) := by
    rw [adjustedProduct_eq h, adjustedProduct_eq h, add_sub_add_comm]
    unfold Y
    ring
  obtain ⟨hxu, hzu⟩ := hi T m hmI n hnI
  obtain ⟨hd, hbY⟩ := hj T m hmJ n hnJ
  have hx := (h.smooth_truncNoise m T).continuous
  have hx' : Continuous (truncNoise f n T - truncNoise f m T).uncurry :=
    (h.smooth_truncNoise n T).continuous.sub hx
  have hz : Continuous (truncZ F f c n T - truncZ F f c m T).uncurry :=
    (h.smooth_truncZ n T).continuous.sub (h.smooth_truncZ m T).continuous
  have hv := (hY T n).1.continuous.mul hx'
  have hw := hd.continuous.mul hx
  have hu := spatial_add_bound (lower_bound hzu hη hb')
    (spatial_add_bound (spatial_multiplier hxu hx' (hY T n).1 (hY T n).2 hB hη)
      (spatial_multiplier (hξ T m).1 hx hd hbY hη hA) hv hw) hz (hv.add hw)
  have htol : η + (9 * B * η + 9 * η * A) = ε :=
    calc
      _ = L * η := by unfold L; ring
      _ = ε := mul_div_cancel₀ _ hL.ne'
  rw [Pi.sub_apply, ← hs, ← Pi.sub_apply, he]
  exact hu.mono htol.le t φ hφ δ hδ h₁ y

end

section

variable {u : Field} {B : ℝ}

private theorem test_norm (hb : SpatialBound u β B) (t : ℝ) (i : Test) :
    ‖tested β u t i‖ ≤ B := by
  rw [tested, norm_eq_abs, abs_div, abs_of_pos (rpow_pos_of_pos i.2.1.property.1 _)]
  exact (div_le_iff₀ (rpow_pos_of_pos i.2.1.property.1 _)).mpr
    (hb t _ i.1.property _ i.2.1.property.1 i.2.1.property.2 _)

private def testCurve (hb : SpatialBound u β B) (t : ℝ) : lp (fun _ : Test => ℝ) ⊤ :=
  ⟨tested β u t, memℓp_infty ⟨B, by rintro _ ⟨i, rfl⟩; exact test_norm hb t i⟩⟩

private theorem curve_continuous (hu : BandKernel u) (hp : β ≤ 0) (hb : SpatialBound u β B) :
    Continuous (testCurve hb) := by
  obtain ⟨D, hD, hd⟩ := hu.derivativeBound
  refine LipschitzWith.continuous (K := ⟨2 * D, by positivity⟩) ?_
  refine LipschitzWith.of_dist_le_mul fun t s => ?_
  rw [dist_eq_norm, Real.dist_eq]
  refine lp.norm_le_of_forall_le (show 0 ≤ 2 * D * |t - s| by positivity) ?_
  rintro ⟨⟨φ, hφ⟩, ⟨δ, hδ, h₁⟩, y⟩
  change ‖spatialPair (u t) φ δ y / δ ^ β - spatialPair (u s) φ δ y / δ ^ β‖ ≤ _
  rw [← sub_div, norm_eq_abs, abs_div, abs_of_pos (rpow_pos_of_pos hδ _),
    div_le_iff₀ (rpow_pos_of_pos hδ _)]
  have hc (t : ℝ) : Continuous (Function.uncurry (fun _ : ℝ => u t)) :=
    hd.continuous.comp (continuous_const.prodMk continuous_snd)
  rw [← spatialPair_sub (hc t) (hc s) hφ hδ 0 y, spatialPair_eq hδ, abs_mul,
    abs_of_nonneg (sq_nonneg _)]
  have ht (x : ℝ) : |u t x - u s x| ≤ D * |t - s| := by
    simpa using hd.increment t x s x
  have hi := abs_integral_dilate_le (g := fun x => u t x - u s x) ht
    ((hφ.smooth_testSlice δ y).continuous.integrable_of_hasCompactSupport
      (hφ.compact_testSlice hδ y)) 1
  simp only [one_mul] at hi
  calc
    _ ≤ δ ^ 2 * (D * |t - s| * (2 / δ ^ 2)) :=
      mul_le_mul_of_nonneg_left (hi.trans (mul_le_mul_of_nonneg_left
        (hφ.integral_testSlice hδ y) (by positivity))) (sq_nonneg _)
    _ = 2 * D * |t - s| := by field_simp
    _ ≤ _ := le_mul_of_one_le_right (by positivity)
      (one_le_rpow_of_pos_of_le_one_of_nonpos hδ h₁ hp)

/-- A compact-time smooth periodic field gives a bounded continuous curve
in each nonpositive spatial test norm in which a uniform bound is known. -/
theorem band_spatialLinfty (hu : BandKernel u) (hp : β ≤ 0) (hB : 0 < B)
    (hb : SpatialBound u β B) : SpatialLinfty u β :=
  ⟨testCurve hb, memLp_top_of_bound (curve_continuous hu hp hb).aestronglyMeasurable B
    (.of_forall fun t => lp.norm_le_of_forall_le hB.le (test_norm hb t)), fun _ _ => rfl⟩

private theorem stable_linfty {g : ℕ → Field} (hg : ∀ n, BandKernel (g n))
    (hp : β ≤ 0) (hB : 0 < B) (hb : ∀ n, SpatialBound (g n) β B)
    (hs : ∀ t, ∀ᶠ n in atTop, g n t = u t) : SpatialLinfty u β := by
  have hu : SpatialBound u β B := fun t φ hφ δ hδ h₁ y =>
    (hs t).exists.elim fun n hn => by rw [← hn]; exact hb n t φ hφ δ hδ h₁ y
  refine ⟨testCurve hu, memLp_top_of_bound ?_ B
    (.of_forall fun t => lp.norm_le_of_forall_le hB.le (test_norm hu t)), fun _ _ => rfl⟩
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (fun n => (curve_continuous (hg n) hp (hb n)).aestronglyMeasurable) (ae_of_all _ ?_)
  intro t
  refine EventuallyEq.tendsto ((hs t).mono fun n hn => ?_)
  ext i
  simp only [testCurve, tested, hn]

end

variable (h : RealBump F f c) (hK : Remainder K) (hk : BoundedPartials K)
include h hK in
theorem product_band (n : ℕ) (T : ℝ) : BandKernel (adjustedProduct F f c K n T) := by
  have hs := smooth_model_global h hK T n
  obtain ⟨hu, _, hv⟩ := h.truncation_bandKernels n T
  obtain ⟨R, hr⟩ := hu.band
  obtain ⟨S, hs'⟩ := hv.band
  refine ⟨(hs.potential.mul hs.driver).sub hs.subtraction,
    fun t => (((hs.period t).2.2).mul (hu.periodic t)).sub (hv.periodic t), max R S, ?_⟩
  intro t ht
  simp [adjustedProduct, hr _ (max_lt_iff.mp ht).1, hs' _ (max_lt_iff.mp ht).2]

private theorem slice_deriv (φ : PlaneTest) (t : ℝ) :
    deriv (fun x => φ (t, x)) = fun x => φ.dx (t, x) := by
  funext x
  rw [PlaneTest.dx, TestFunction.lineDerivCLM_eq_fderivCLM,
    TestFunction.fderivCLM_apply_of_le _ (by simp)]
  have hd : HasDerivAt (fun y => (t, y)) (0, 1) x :=
    (hasDerivAt_const _ t).prodMk (hasDerivAt_id' x)
  exact ((φ.contDiff.differentiable (by simp) (t, x)).hasFDerivAt.comp_hasDerivAt x hd).deriv

private theorem slice_domination (σ B : ℝ) (φ : PlaneTest) :
    ∃ b : ℝ → ℝ, Integrable b ∧ ∀ u : Field, Continuous u.uncurry →
      SpatialBound u σ B → ∀ t, ‖∫ x, u t x * φ (t, x)‖ ≤ b t := by
  obtain ⟨R, _, hr⟩ := φ.exists_radius
  obtain ⟨C, _, hc⟩ := TimeSlicing.compact_bound σ B R
  refine ⟨(Icc (-R) R).indicator (fun _ => C * (φ.size + 1)),
    (integrableOn_const isCompact_Icc.measure_lt_top.ne).integrable_indicator measurableSet_Icc, ?_⟩
  intro u hu hb t
  have hu' (t : ℝ) : Continuous (u t) := hu.comp (continuous_const.prodMk continuous_id)
  have hd : SpatialTested (TimeSlicing.ofField u t) σ B := by
    intro ψ hψ δ hδ h₁ y
    rw [TimeSlicing.ofField_apply hu']
    exact hb t ψ hψ δ hδ h₁ y
  by_cases ht : t ∈ Icc (-R) R
  · rw [indicator_of_mem ht, Real.norm_eq_abs]
    let ψ := (PlaneTestTwo.ofSmooth φ).slice t
    have he : ⇑ψ = fun x => φ (t, x) :=
      funext fun x => congrFun (PlaneTestTwo.ofSmooth_apply φ) (t, x)
    have hs (x : ℝ) (hx : ψ x ≠ 0) : |x| ≤ R :=
      (le_max_right ‖t‖ ‖x‖).trans
        (hr (t, x) (subset_tsupport _ (fun h => hx ((congrFun he x).trans h))))
    have hsize := le_add_of_nonneg_right (a := φ.size) zero_le_one
    have hb' : |TimeSlicing.ofField u t ψ| ≤ C * (φ.size + 1) := by
      refine hc _ hd ψ hs _ (add_pos_of_nonneg_of_pos φ.size_nonneg zero_lt_one) ?_
      intro x
      rw [he, slice_deriv, slice_deriv]
      exact ⟨(φ.le_size _).trans hsize, (φ.dx_le_size _).trans hsize,
        (φ.dx_dx_le_size _).trans hsize⟩
    simpa only [TimeSlicing.ofField_apply hu', he] using hb'
  have hz (x : ℝ) : φ (t, x) = 0 := image_eq_zero_of_notMem_tsupport
    (fun h => ht (abs_le.mp ((le_max_left ‖t‖ ‖x‖).trans (hr _ h))))
  simp [hz, indicator_of_notMem ht]

include h hK hk

/-- Identify the uncentred model distribution on arbitrary plane tests.
The domination is on the signed spatial pairings as functions of time. -/
theorem product_slices (T : ℝ) (φ : PlaneTest) :
    Integrable (fun t => ∫ x, productField F f c K T t x * φ (t, x)) ∧
    (adjustedLimit F f c K T).product φ = ∫ t, ∫ x, productField F f c K T t x * φ (t, x) := by
  let w (n : ℕ) (t : ℝ) := ∫ x, adjustedProduct F f c K n T t x * φ (t, x)
  let v (t : ℝ) := ∫ x, productField F f c K T t x * φ (t, x)
  have hs (t : ℝ) : ∀ᶠ n in atTop, w n t = v t :=
    (product_stable_slice h hK T t).mono fun n hn => by simp only [w, v, hn]
  have hm (n : ℕ) : AEStronglyMeasurable (w n) := by
    have hu := product_continuous_global h hK n T
    have hi : Integrable (fun p : Point => adjustedProduct F f c K n T p.1 p.2 * φ p)
        (volume.prod volume) :=
      (hu.mul φ.continuous).integrable_of_hasCompactSupport φ.hasCompactSupport.mul_left
    exact hi.integral_prod_left.aestronglyMeasurable
  obtain ⟨B, _, hb⟩ := product_spatial_bounds h hK hk (β := 5 / 4) (by norm_num) (by norm_num)
  obtain ⟨b, hi, hb'⟩ := slice_domination (-(5 / 4)) B φ
  have hw (n : ℕ) (t : ℝ) : ‖w n t‖ ≤ b t :=
    hb' _ (product_continuous_global h hK n T) (hb T n) t
  have hl : ∀ᵐ t : ℝ, Tendsto (fun n => w n t) atTop (𝓝 (v t)) :=
    ae_of_all _ fun t => EventuallyEq.tendsto (hs t)
  have hv : Integrable v := hi.mono' (aestronglyMeasurable_of_tendsto_ae atTop hm hl)
    (ae_of_all _ fun t => (hs t).exists.elim fun n hn => hn ▸ hw n t)
  have he : Continuous (fun d : PlaneDistribution => d φ) := continuous_eval_const _
  have hp : Tendsto (fun n => ∫ t, w n t) atTop (𝓝 ((adjustedLimit F f c K T).product φ)) :=
    ((he.tendsto _).comp (truncation_tendsto_product h hK T)).congr fun n =>
      inducedDistribution_apply (product_continuous_global h hK n T) φ
  exact ⟨hv, tendsto_nhds_unique hp (tendsto_integral_filter_of_dominated_convergence b
    (.of_forall hm) (.of_forall fun n => ae_of_all _ (hw n)) hi hl)⟩

/-- The centred product at a general base point, including after T. -/
theorem centered_product_slices (T : ℝ) (z : Point) (φ : PlaneTest) :
    let d := adjustedLimit F f c K T
    realise d z (unit .product) φ =
      ∫ t, ∫ x, (productField F f c K T t x - d.Q z.1 z.2 * noise f T t x) * φ (t, x) := by
  let a := (adjustedLimit F f c K T).Q z.1 z.2
  obtain ⟨hi, hp⟩ := product_slices h hK hk T φ
  obtain ⟨hj, hξ⟩ := (h.spatial_driver T).represents φ
  have he : realise (adjustedLimit F f c K T) z (unit .product) =
      (adjustedLimit F f c K T).product - a • noiseDistribution f T := by
    simp [realise, unit, a, adjustedLimit]
  dsimp only
  rw [he, sub_apply, smul_apply, smul_eq_mul, hp, hξ, ← integral_const_mul,
    ← integral_sub hi (hj.const_mul a)]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  obtain ⟨n, hs, hx, _⟩ := ((product_stable_slice h hK T t).and (h.stable_slice T t)).exists
  have hi' {u : Field} (hu : Continuous u.uncurry) : Integrable (fun x => u t x * φ (t, x)) := by
    have hc : Continuous (fun x => u t x * φ (t, x)) :=
      (hu.mul φ.continuous).comp (continuous_const.prodMk continuous_id)
    exact hc.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact
        (φ.hasCompactSupport.isCompact.image continuous_snd)
        (fun x hx => ⟨(t, x), subset_tsupport _ (mul_ne_zero_iff.mp hx).2, rfl⟩))
  dsimp only
  rw [← hs, ← hx, ← integral_const_mul, ← integral_sub
    (hi' (product_continuous_global h hK n T))
    ((hi' (h.smooth_truncNoise n T).continuous).const_mul a)]
  simp only [a, sub_mul, mul_assoc]

/-- The spatial limit in Proposition 4.1 on the whole time axis, with
its distributional identification on both the uncentred and centred product. -/
theorem spatial_product (T : ℝ) (hb : 1 < β) (hb' : β < 4 / 3) :
    SpatialProduct F f c K T β := by
  obtain ⟨B, hB, hbnd⟩ := product_spatial_bounds h hK hk hb hb'
  exact ⟨stable_linfty (fun n => product_band h hK n T) (by linarith : -β ≤ 0) hB
      (hbnd T) (product_stable_slice h hK T),
    fun ε hε => (product_spatial_convergence h hK hk hb hb' ε hε).imp fun _ hJ => hJ T,
    product_slices h hK hk T, centered_product_slices h hK hk T⟩

end GPAM.Six
