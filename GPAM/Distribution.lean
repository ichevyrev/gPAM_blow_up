module

public import GPAM.PlaneTest
public import GPAM.Limits
public import GPAM.LocalData
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# Distributional limits on the space-time cover

For each test the truncations yield a convergent sequence. Regard that sequence
as a continuous function on the one-point compactification of the naturals.
The spatial seminorm estimate gives continuity of the resulting linear map on
each fixed compact support, and hence on the entire space of tests. Joint
continuity of evaluation then upgrades pointwise convergence to convergence
uniform on compact families of tests, the topology of Mathlib distributions.
-/

@[expose] public section

noncomputable section

open MeasureTheory TopologicalSpace Set Filter
open scoped Distributions Topology

namespace GPAM

theorem inducedDistribution_add {u v : ℝ → ℝ → ℝ}
    (hu : Continuous u.uncurry) (hv : Continuous v.uncurry) :
    inducedDistribution (u + v) = inducedDistribution u + inducedDistribution v :=
  Distribution.ofFun_add (hu.locallyIntegrable.locallyIntegrableOn _)
    (hv.locallyIntegrable.locallyIntegrableOn _)

theorem inducedDistribution_neg (u : ℝ → ℝ → ℝ) :
    inducedDistribution (-u) = -inducedDistribution u :=
  Distribution.ofFun_neg (f := u.uncurry)

theorem inducedDistribution_sub {u v : ℝ → ℝ → ℝ}
    (hu : Continuous u.uncurry) (hv : Continuous v.uncurry) :
    inducedDistribution (u - v) = inducedDistribution u - inducedDistribution v := by
  have hv' : Continuous (-v).uncurry := hv.neg
  rw [sub_eq_add_neg, inducedDistribution_add hu hv', inducedDistribution_neg, sub_eq_add_neg]

theorem inducedDistribution_smul (a : ℝ) (u : ℝ → ℝ → ℝ) :
    inducedDistribution (a • u) = a • inducedDistribution u :=
  Distribution.ofFun_smul (f := u.uncurry) a

variable {u : ℕ → ℝ → ℝ → ℝ}

private theorem induced_pointwise (hu : ∀ n, Continuous (u n).uncurry)
    (ht : ∀ φ : ℝ → ℝ → ℝ, UnitTest φ → ∀ δ : ℝ, 0 < δ →
      Tendsto (fun n ↦ testPair (u n) φ δ 0 0) atTop (𝓝 (pairingLimit u φ δ 0 0)))
    (φ : PlaneTest) : ∃ L, Tendsto (fun n ↦ inducedDistribution (u n) φ) atTop (𝓝 L) := by
  by_cases hφ : φ = 0
  · exact ⟨0, by simp [hφ]⟩
  obtain ⟨δ, hδ, hs⟩ := φ.exists_radius
  have h := ht _ (PlaneTest.unit_normalized hφ hδ hs) δ (zero_lt_one.trans_le hδ)
  refine ⟨_, (h.const_mul (δ ^ 5 * φ.size)).congr (fun n ↦ ?_)⟩
  exact (PlaneTest.induced_normalized (hu n) hφ hδ).symm

section CompactConvergence

variable {U : ℕ → PlaneDistribution}

private theorem seq_ext {f g : C(OnePoint ℕ, ℝ)} (h : ∀ n : ℕ, f n = g n) : f = g :=
  DFunLike.coe_injective (OnePoint.denseRange_coe.equalizer f.continuous g.continuous (funext h))

private def seqMap
    (hU : ∀ φ : PlaneTest, ∃ L, Tendsto (fun n ↦ U n φ) atTop (𝓝 L)) :
    PlaneTest →ₗ[ℝ] C(OnePoint ℕ, ℝ) where
  toFun φ := OnePoint.continuousMapMkNat (fun n ↦ U n φ) _ (tendsto_nhds_limUnder (hU φ))
  map_add' φ ψ := seq_ext fun n ↦ map_add (U n) φ ψ
  map_smul' c φ := seq_ext fun n ↦ map_smul (U n) c φ

private theorem continuous_seqMap
    (hU : ∀ φ : PlaneTest, ∃ L, Tendsto (fun n ↦ U n φ) atTop (𝓝 L))
    (hb : ∀ δ : ℝ, 1 ≤ δ → ∃ A : ℝ, ∀ φ : PlaneTest, (∀ p ∈ tsupport φ, ‖p‖ ≤ δ) →
      ∀ n, ‖U n φ‖ ≤ A * φ.size) :
    Continuous (seqMap hU) := by
  rw [TestFunction.continuous_iff_continuous_comp]
  intro K hK
  obtain ⟨R, hR⟩ := K.isCompact.isBounded.exists_norm_le
  obtain ⟨A, hA⟩ := hb (max 1 R) (le_max_left ..)
  let ι : 𝓓^{⊤}_{K}(ℝ × ℝ, ℝ) →L[ℝ] PlaneTest := TestFunction.ofSupportedInCLM ℝ hK
  let L := (seqMap hU).comp ι.toLinearMap
  apply continuous_of_tendsto_nhds_zero L
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hs : Tendsto (fun φ ↦ A * (ι φ).size) (𝓝 0) (𝓝 0) := by
    simpa using ((PlaneTest.continuous_size.comp ι.continuous).const_mul A).tendsto 0
  apply squeeze_zero (fun _ ↦ norm_nonneg _) _ hs
  intro φ
  have hφ : ∀ p ∈ tsupport (ι φ), ‖p‖ ≤ max 1 R :=
    fun p hp ↦ (hR p (φ.tsupport_subset hp)).trans (le_max_right ..)
  apply (ContinuousMap.norm_le_of_nonempty _).mpr
  rw [OnePoint.forall]
  exact ⟨le_of_tendsto (tendsto_nhds_limUnder (hU (ι φ))).norm
    (Eventually.of_forall (hA _ hφ)), hA _ hφ⟩

/-- Pointwise convergence and a uniform bound by the spatial test seminorm
on each fixed compact support suffice for convergence as distributions. -/
theorem distributional_limit
    (hU : ∀ φ : PlaneTest, ∃ L, Tendsto (fun n ↦ U n φ) atTop (𝓝 L))
    (hb : ∀ δ : ℝ, 1 ≤ δ → ∃ A : ℝ, ∀ φ : PlaneTest, (∀ p ∈ tsupport φ, ‖p‖ ≤ δ) →
      ∀ n, ‖U n φ‖ ≤ A * φ.size) :
    ∃ V : PlaneDistribution, Tendsto U atTop (𝓝 V) := by
  let L : PlaneTest →L[ℝ] C(OnePoint ℕ, ℝ) :=
    { toLinearMap := seqMap hU, cont := continuous_seqMap hU hb }
  let V : PlaneDistribution := (ContinuousMap.evalCLM ℝ OnePoint.infty).comp L
  refine ⟨V, ?_⟩
  apply (UniformConvergenceCLM.tendsto_iff_tendstoUniformlyOn (RingHom.id ℝ) ℝ _).mpr
  intro K hK
  change IsCompact K at hK
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hc : Continuous (fun p : OnePoint ℕ × PlaneTest ↦
      dist (L p.2 OnePoint.infty) (L p.2 p.1)) :=
    ((L.continuous.comp continuous_snd).eval continuous_const).dist
      ((L.continuous.comp continuous_snd).eval continuous_fst)
  have he : ∀ᶠ i in 𝓝 (OnePoint.infty : OnePoint ℕ), ∀ φ ∈ K,
      dist (L φ OnePoint.infty) (L φ i) < ε := by
    apply hK.eventually_forall_of_forall_eventually
    intro φ _
    exact (hc.tendsto (OnePoint.infty, φ)).eventually
      (gt_mem_nhds (show dist (L φ OnePoint.infty) (L φ OnePoint.infty) < ε by simpa using hε))
  exact ((OnePoint.continuous_iff_from_nat id).mp continuous_id).eventually he

end CompactConvergence

/-- Uniform testing bounds and convergence on the rescaled unit tests give
convergence in the compact convergence topology of distributions. -/
theorem tendsto_inducedDistribution (hu : ∀ n, Continuous (u n).uncurry)
    {a C : ℝ} (hb : ∀ n, TestBound (u n) a C)
    (ht : ∀ φ : ℝ → ℝ → ℝ, UnitTest φ → ∀ δ : ℝ, 0 < δ →
      Tendsto (fun n ↦ testPair (u n) φ δ 0 0) atTop (𝓝 (pairingLimit u φ δ 0 0))) :
    Tendsto (fun n ↦ inducedDistribution (u n)) atTop
      (𝓝 (limUnder atTop (fun n ↦ inducedDistribution (u n)))) := by
  apply tendsto_nhds_limUnder
  apply distributional_limit (induced_pointwise hu ht)
  intro δ hδ
  refine ⟨δ ^ 5 * (C * δ ^ a), fun φ hs n ↦ ?_⟩
  exact (PlaneTest.induced_bound (hu n) (hb n) hδ φ hs).trans_eq (mul_right_comm ..)

/-- Limit of the scalar driver on the whole space-time cover. -/
def noiseDistribution (f : ℝ → ℝ) (T : ℝ) : PlaneDistribution :=
  limUnder atTop (fun n ↦ inducedDistribution (truncNoise f n T))

/-- Limit of the centered second level `Z` on the same cover. -/
def centeredDistribution (F f c : ℝ → ℝ) (T : ℝ) : PlaneDistribution :=
  limUnder atTop (fun n ↦ inducedDistribution (truncZ F f c n T))

/-- Translate only the spatial coordinate of a test. -/
def PlaneTest.translateSpace (φ : PlaneTest) (a : ℝ) : PlaneTest where
  toFun p := φ (p + (0, a))
  contDiff' := φ.contDiff.comp (contDiff_id.add contDiff_const)
  hasCompactSupport' := φ.hasCompactSupport.comp_homeomorph (Homeomorph.addRight (0, a))
  tsupport_subset' := subset_univ _

@[simp] theorem PlaneTest.translateSpace_apply (φ : PlaneTest) (a t x : ℝ) :
    φ.translateSpace a (t, x) = φ (t, x + a) := by
  change φ ((t, x) + (0, a)) = _
  simp

theorem periodic_distribution {U : PlaneDistribution} {a : ℝ}
    (hu : ∀ n, Continuous (u n).uncurry)
    (hp : ∀ n t, Function.Periodic (u n t) a)
    (ht : Tendsto (fun n ↦ inducedDistribution (u n)) atTop (𝓝 U)) (φ : PlaneTest) :
    U (φ.translateSpace a) = U φ := by
  have hc (ψ : PlaneTest) : Continuous (fun V : PlaneDistribution ↦ V ψ) := continuous_eval_const _
  refine tendsto_nhds_unique (((hc _).tendsto _).comp ht)
    ((((hc _).tendsto _).comp ht).congr (fun n ↦ ?_))
  change inducedDistribution (u n) φ = inducedDistribution (u n) (φ.translateSpace a)
  rw [inducedDistribution_apply (hu n), inducedDistribution_apply (hu n)]
  congr 1
  funext t
  rw [← integral_add_right_eq_self (fun x ↦ u n t x * φ (t, x)) a]
  simp only [hp n t _, PlaneTest.translateSpace_apply]

namespace RealBump

variable {F f c : ℝ → ℝ} (h : RealBump F f c)
include h

theorem tendsto_distributions (T : ℝ) :
    Tendsto (fun n ↦ inducedDistribution (truncNoise f n T)) atTop (𝓝 (noiseDistribution f T)) ∧
    Tendsto (fun n ↦ inducedDistribution (truncZ F f c n T)) atTop
      (𝓝 (centeredDistribution F f c T)) := by
  obtain ⟨C, _, hC⟩ := h.truncation_bounds (p := 5 / 4) (by norm_num) (by norm_num)
  exact ⟨tendsto_inducedDistribution (fun n ↦ (h.smooth_truncNoise n T).continuous)
    (fun n ↦ (hC T n).1) (fun _ hφ _ hδ ↦ (h.tendsto_truncations T hφ hδ 0 0).1),
    tendsto_inducedDistribution (fun n ↦ (h.smooth_truncZ n T).continuous)
      (fun n ↦ (hC T n).2) (fun _ hφ _ hδ ↦ (h.tendsto_truncations T hφ hδ 0 0).2)⟩

/-- Both limits are spatially periodic distributions on the cover. -/
theorem distributions_periodic (T : ℝ) (φ : PlaneTest) :
    noiseDistribution f T (φ.translateSpace (2 * Real.pi)) = noiseDistribution f T φ ∧
    centeredDistribution F f c T (φ.translateSpace (2 * Real.pi)) =
      centeredDistribution F f c T φ := by
  obtain ⟨hξ, hZ⟩ := h.tendsto_distributions T
  exact ⟨periodic_distribution (fun n ↦ (h.smooth_truncNoise n T).continuous)
    (fun n ↦ truncNoise_periodic f n T) hξ φ,
    periodic_distribution (fun n ↦ (h.smooth_truncZ n T).continuous)
      (fun n ↦ truncZ_periodic F f c n T) hZ φ⟩

/-- The previously constructed scalar pairing limits are the evaluations
of these distributions on every smooth rescaled unit test. -/
theorem distributions_rescaled (T : ℝ) (φ : PlaneTest)
    (hφ : UnitTest (fun t x ↦ φ (t, x))) {δ : ℝ} (hδ : 0 < δ) (s y : ℝ) :
    noiseDistribution f T (φ.rescaled hφ hδ s y) =
      pairingLimit (fun n ↦ truncNoise f n T) (fun t x ↦ φ (t, x)) δ s y ∧
    centeredDistribution F f c T (φ.rescaled hφ hδ s y) =
      pairingLimit (fun n ↦ truncZ F f c n T) (fun t x ↦ φ (t, x)) δ s y := by
  obtain ⟨hξ, hZ⟩ := h.tendsto_distributions T
  obtain ⟨hξ', hZ'⟩ := h.tendsto_truncations T hφ hδ s y
  have he : Continuous (fun V : PlaneDistribution ↦ V (φ.rescaled hφ hδ s y)) :=
    continuous_eval_const _
  constructor
  · exact tendsto_nhds_unique ((he.tendsto _).comp hξ)
      (hξ'.congr (fun n ↦ (PlaneTest.induced_rescaled (h.smooth_truncNoise n T).continuous
        φ hφ hδ s y).symm))
  · exact tendsto_nhds_unique ((he.tendsto _).comp hZ)
      (hZ'.congr (fun n ↦ (PlaneTest.induced_rescaled (h.smooth_truncZ n T).continuous
        φ hφ hδ s y).symm))

/-- The order bounds of §3 hold directly for the limiting distributions. -/
theorem distributions_rescaled_bound {p : ℝ} (hp : 1 < p) (hp' : p < 4 / 3) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, ∀ φ : PlaneTest,
      ∀ hφ : UnitTest (fun t x ↦ φ (t, x)), ∀ δ : ℝ, ∀ hδ : 0 < δ, ∀ s y : ℝ,
      let ψ := φ.rescaled hφ hδ s y
      |noiseDistribution f T ψ| ≤ C * δ ^ (-p) ∧
        |centeredDistribution F f c T ψ| ≤ C * δ ^ (2 - 2 * p) := by
  obtain ⟨C, hC, hB⟩ := h.truncation_bounds hp hp'
  refine ⟨C, hC, fun T φ hφ δ hδ s y ↦ ?_⟩
  obtain ⟨hξ, hZ⟩ := h.distributions_rescaled T φ hφ hδ s y
  obtain ⟨hξ', hZ'⟩ := h.tendsto_truncations T hφ hδ s y
  dsimp only
  rw [hξ, hZ]
  exact ⟨le_of_tendsto hξ'.abs (Eventually.of_forall fun n ↦ (hB T n).1 _ hφ δ hδ s y),
    le_of_tendsto hZ'.abs (Eventually.of_forall fun n ↦ (hB T n).2 _ hφ δ hδ s y)⟩

/-- At small scales the driver has order at least `-1-ε` and the centered
product has order at least `-ε`, for every positive loss `ε`. -/
theorem distributions_regularity {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, ∀ φ : PlaneTest,
      ∀ hφ : UnitTest (fun t x ↦ φ (t, x)), ∀ δ : ℝ, ∀ hδ : 0 < δ, δ ≤ 1 → ∀ s y : ℝ,
      let ψ := φ.rescaled hφ hδ s y
      |noiseDistribution f T ψ| ≤ C * δ ^ (-1 - ε) ∧
        |centeredDistribution F f c T ψ| ≤ C * δ ^ (-ε) := by
  let a := min (ε / 2) (1 / 6)
  have ha : 0 < a := by unfold a; positivity
  have ha₁ : a ≤ ε / 2 := min_le_left ..
  have ha₂ : a ≤ 1 / 6 := min_le_right ..
  obtain ⟨C, hC, hB⟩ := h.distributions_rescaled_bound (p := 1 + a) (by linarith) (by linarith)
  refine ⟨C, hC, fun T φ hφ δ hδ hδ' s y ↦ ?_⟩
  obtain ⟨hξ, hZ⟩ := hB T φ hφ δ hδ s y
  exact ⟨hξ.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hδ hδ' (by linarith)) hC.le),
    hZ.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hδ hδ' (by linarith)) hC.le)⟩

omit h in
private theorem pair_on_interval {u v φ : ℝ → ℝ → ℝ} (hφ : UnitTest φ)
    {δ s : ℝ} (hδ : 0 < δ) (y : ℝ)
    (he : ∀ t ∈ Icc (s - δ ^ 2) (s + δ ^ 2), u t = v t) :
    testPair u φ δ s y = testPair v φ δ s y := by
  unfold testPair
  congr 1
  funext t
  by_cases ht : t ∈ Icc (s - δ ^ 2) (s + δ ^ 2)
  · rw [he t ht]
  · simp [hφ.scaledTest_time_zero hδ ht]

/-- Agreement on every rescaled unit test carried by the classical region,
including the tests which are merely continuous in time. -/
theorem pairingLimits_before {φ : ℝ → ℝ → ℝ} (hφ : UnitTest φ)
    {δ s T : ℝ} (hδ : 0 < δ) (hs : s + δ ^ 2 < T) (y : ℝ) :
    pairingLimit (fun n ↦ truncNoise f n T) φ δ s y =
      testPair (noise f T) φ δ s y ∧
    pairingLimit (fun n ↦ truncZ F f c n T) φ δ s y =
      testPair (fun t x ↦ spatialPotential F T t x * noise f T t x - counterterm c T t x)
        φ δ s y := by
  obtain ⟨hξ, hZ⟩ := h.tendsto_truncations T hφ hδ s y
  constructor
  · refine tendsto_nhds_unique hξ (tendsto_const_nhds.congr' ?_)
    filter_upwards [h.eventually_truncations_eq_past hs] with n hn
    exact (pair_on_interval hφ hδ y (fun t ht ↦ (hn t ht.2).1)).symm
  · refine tendsto_nhds_unique hZ (tendsto_const_nhds.congr' ?_)
    filter_upwards [h.eventually_truncations_eq_past hs] with n hn
    exact (pair_on_interval hφ hδ y (fun t ht ↦ (hn t ht.2).2.2.2)).symm

omit h in
theorem before_bound {T : ℝ} {φ : PlaneTest}
    (hs : tsupport φ ⊆ {p | p.1 < T}) :
    ∃ t : ℝ, t < T ∧ ∀ p ∈ tsupport φ, p.1 ≤ t := by
  rcases (tsupport φ).eq_empty_or_nonempty with hφ | hφ
  · exact ⟨T - 1, sub_lt_self _ zero_lt_one, by simp [hφ]⟩
  obtain ⟨p, hp, hm⟩ := (show IsCompact (tsupport φ) from φ.hasCompactSupport).exists_isMaxOn
    hφ continuous_fst.continuousOn
  exact ⟨p.1, hs hp, fun q hq ↦ hm hq⟩

omit h in
theorem identify_distribution {U : PlaneDistribution} {φ : PlaneTest}
    (hu : ∀ n, Continuous (u n).uncurry)
    (ht : Tendsto (fun n ↦ inducedDistribution (u n)) atTop (𝓝 U))
    (v : ℝ → ℝ → ℝ) (he : ∀ᶠ n in atTop, ∀ p ∈ tsupport φ, u n p.1 p.2 = v p.1 p.2) :
    U φ = ∫ t, ∫ x, v t x * φ (t, x) := by
  have hc : Continuous (fun V : PlaneDistribution ↦ V φ) := continuous_eval_const _
  refine tendsto_nhds_unique ((hc.tendsto _).comp ht) (tendsto_const_nhds.congr' ?_)
  filter_upwards [he] with n hn
  change _ = inducedDistribution (u n) φ
  rw [inducedDistribution_apply (hu n)]
  congr 1
  funext t
  congr 1
  funext x
  by_cases hp : (t, x) ∈ tsupport φ
  · rw [hn (t, x) hp]
  · simp [image_eq_zero_of_notMem_tsupport hp]

/-- On every smooth test supported strictly before explosion the distributions
are the original driver and the centered product of the classical fields. -/
theorem distributions_before {T : ℝ} (φ : PlaneTest) (hs : tsupport φ ⊆ {p | p.1 < T}) :
    noiseDistribution f T φ = (∫ t, ∫ x, noise f T t x * φ (t, x)) ∧
    centeredDistribution F f c T φ = (∫ t, ∫ x,
      (spatialPotential F T t x * noise f T t x - counterterm c T t x) * φ (t, x)) := by
  obtain ⟨t, ht, hφ⟩ := before_bound hs
  obtain ⟨hξ, hZ⟩ := h.tendsto_distributions T
  constructor
  · apply identify_distribution (fun n ↦ (h.smooth_truncNoise n T).continuous) hξ (noise f T)
    filter_upwards [h.eventually_truncations_eq_past ht] with n hn p hp
    exact congrFun (hn p.1 (hφ p hp)).1 p.2
  · apply identify_distribution (fun n ↦ (h.smooth_truncZ n T).continuous) hZ
      (fun s y ↦ spatialPotential F T s y * noise f T s y - counterterm c T s y)
    filter_upwards [h.eventually_truncations_eq_past ht] with n hn p hp
    exact congrFun (hn p.1 (hφ p hp)).2.2.2 p.2

end RealBump

end GPAM
