module

public import GPAM.DensityHeat
public import GPAM.GlobalLimit
import all GPAM.DensityPacket

/-!
# Causal convolution of the distributional driver

We commute both spatial derivatives through the genuine Gaussian integral
of the continuous primitive. This identifies the singular convolution
on arbitrary tests, including those meeting the explosion time.
-/

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff
namespace GPAM.Six
open Negative

variable {F f c : ℝ → ℝ} {K u : Field} {A B t : ℝ}

private theorem packet_integrable (hc : Continuous u.uncurry) (hb : ∀ t x, |u t x| ≤ B)
    (A t x : ℝ) : Integrable (lagSample u t x) (lags A) :=
  (density_lags A).bdd_mul
    (hc.comp (show Continuous (fun p : ℝ × ℝ =>
      (t-p.1,x + 2 * √p.1 * p.2)) by fun_prop)).aestronglyMeasurable
    (ae_of_all _ fun p => hb (t-p.1) _)

private theorem rough_packet (hc : Continuous u.uncurry) (hb : ∀ t x, |u t x| ≤ B)
    {D : ℝ} (hd : ∀ s < D, ∀ y, u s y = 0) (ht : t-D ≤ A) :
    gaussianPotential u t = packet A u t := by
  funext x
  rw [packet, integral_prod _ (packet_integrable hc hb A t x)]
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    Ioc_subset_Ioi_self (fun s hs => ?_)
  have ha : A < s := lt_of_not_ge (fun h => hs.2 ⟨hs.1,h⟩)
  simp [hd (t-s) (by linarith)]

private theorem rough_continuous (hc : Continuous u.uncurry) (hb : ∀ t x, |u t x| ≤ B)
    {D : ℝ} (hd : ∀ s < D, ∀ y, u s y = 0) :
    Continuous (gaussianPotential u).uncurry := by
  refine continuous_iff_continuousAt.mpr fun p => ?_
  let A := p.1 + 1 - D
  have ha : Continuous (packet A u).uncurry :=
    continuous_of_dominated (F := fun z q : ℝ × ℝ => lagSample u z.1 z.2 q)
      (fun z => (packet_integrable hc hb A _ _).aestronglyMeasurable)
      (fun z => ae_of_all _ fun q => lagSample_bound hb z.1 z.2 q)
      ((density_lags A).abs.const_mul B) (ae_of_all _ fun q =>
        (hc.comp (show Continuous (fun z : ℝ × ℝ =>
          (z.1-q.1,z.2 + 2 * √q.1 * q.2)) by fun_prop)).mul continuous_const)
  apply ha.continuousAt.congr
  filter_upwards [continuousAt_fst.eventually (gt_mem_nhds (lt_add_one p.1))] with q hq
  exact congrFun (rough_packet hc hb hd (by unfold A; linarith : q.1 - D ≤ A)).symm q.2

private theorem derivative_commutes (hu : BandKernel u) (t : ℝ) :
    deriv (gaussianPotential u t) = gaussianPotential (kernelDx u) t := by
  obtain ⟨M,hm⟩ := hu.band
  obtain ⟨N,hn⟩ := hu.dx.band
  rw [gaussian_packet hu hm (le_max_left (t+M) (t+N)),
    gaussian_packet hu.dx hn (le_max_right (t+M) (t+N))]
  exact funext fun x => (packet_dx hu _ t x).deriv

public theorem gaussian_truncation (h : RealBump F f c) (n : ℕ) (T : ℝ) :
    gaussianPotential (truncNoise f n T) = heatPotential F n T := by
  have hu := (h.truncation_bandKernels n T).1
  obtain ⟨M,hm⟩ := hu.band
  obtain ⟨b,_,hz⟩ := heatPotential_zero F T
  funext t x
  let a := min (min b (-M)) t - 1
  have ha : a < b ∧ a < -M ∧ a < t := by
    have := lt_min_iff.mp (show a < min (min b (-M)) t from sub_lt_self _ one_pos)
    exact ⟨(lt_min_iff.mp this.1).1,(lt_min_iff.mp this.1).2,this.2⟩
  have ht := sub_nonneg.mpr ha.2.2.le
  have e := heat_formula_from_zero (gaussian_smooth hu) (gaussian_periodic hu)
    (fun y => congrFun (gaussian_past hm ha.2.1) y) (t-a) ht x
  have e' := heat_formula_from_zero (h.smooth_heatPotential n T) (heatPotential_periodic F n T)
    (hz _ ha.1 n) (t-a) ht x
  rw [add_sub_cancel,gaussian_heat hu] at e
  rw [add_sub_cancel] at e'
  simp_rw [h.heatPotential_eq] at e'
  exact Complex.ofReal_injective (e.trans e'.symm)

private theorem dxx_truncation (h : RealBump F f c) (n : ℕ) (T : ℝ) (φ : PlaneTest) :
    inducedDistribution (heatPotential F n T) φ =
      -inducedDistribution (gaussianPotential (truncPotential F n T)) (PlaneTest.dx (PlaneTest.dx φ)) := by
  have hu := (h.truncation_bandKernels n T).2.1
  refine induced_dx_dx (gaussian_smooth hu) (h.smooth_heatPotential n T).continuous ?_ φ
  intro t x
  rw [derivative_commutes hu,derivative_commutes hu.dx,← gaussian_truncation h n T]
  simp only [gaussianPotential,kernelDx,h.truncNoise_eq,neg_mul,integral_neg]

private theorem integral_limit {v : ℕ → Field} (hv : ∀ n, Continuous (v n).uncurry)
    (hu : Continuous u.uncurry) (ht : ∀ t x, Tendsto (fun n => v n t x) atTop (𝓝 (u t x)))
    (φ : PlaneTest) (hb : ∀ n, ∀ p ∈ tsupport φ, |v n p.1 p.2| ≤ B) :
    Tendsto (fun n => inducedDistribution (v n) φ) atTop (𝓝 (inducedDistribution u φ)) := by
  have he (f : Field) (hf : Continuous f.uncurry) :
      inducedDistribution f φ = ∫ p : ℝ × ℝ, φ p * f p.1 p.2 :=
    Distribution.ofFun_apply (hf.locallyIntegrable.locallyIntegrableOn _)
  simp_rw [he _ (hv _),he _ hu]
  refine tendsto_integral_of_dominated_convergence (fun p => ‖φ p‖ * B)
    (fun n => (φ.continuous.mul (hv n)).aestronglyMeasurable)
    ((φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport).norm.mul_const B) ?_
    (ae_of_all _ fun p => (ht p.1 p.2).const_mul _)
  intro n
  refine ae_of_all _ fun p => ?_
  by_cases hp : p ∈ tsupport φ
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hb n p hp) (norm_nonneg _)
  simp [image_eq_zero_of_notMem_tsupport hp]

private theorem convolved_limit (h : RealBump F f c) (T : ℝ) (φ : PlaneTest) :
    Tendsto (fun n => inducedDistribution (gaussianPotential (truncPotential F n T)) φ)
      atTop (𝓝 (inducedDistribution (gaussianPotential (spatialPotential F T)) φ)) := by
  obtain ⟨C,hC,hb⟩ := h.holder_truncPotential (p := 5/4) (by norm_num) (by norm_num)
  have hc := h.continuous_spatialPotential T
  have hB := (show ParabolicHolder (spatialPotential F T) (2 - 5/4) C from
    ParabolicHolder.of_tendsto (h.tendsto_truncPotential T) (Eventually.of_forall (hb T))).bound
  let D := T - (log 2)⁻¹
  have hz (t : ℝ) (ht : t < D) := h.spatialPotential_outside_band
    (T := T) (t := t) (fun hs => ht.not_ge (by unfold D; linarith [hs.1]))
  have hzn (n : ℕ) (t : ℝ) (ht : t < D) (y : ℝ) : truncPotential F n T t y = 0 :=
    (truncations_outside_band F f c n (T := T) (t := t)
      (fun hs => ht.not_ge (by unfold D; linarith [hs.1])) y).2.1
  have hu (n : ℕ) := (h.truncation_bandKernels n T).2.1
  obtain ⟨M,hm⟩ := φ.hasCompactSupport.exists_bound_of_continuousOn
    (f := fun p : ℝ × ℝ => p.1) continuous_fst.continuousOn
  let b (_A : ℝ) (q : ℝ × ℝ) := C * |density q.2|
  have hi (A : ℝ) : Integrable (b A) (lags A) := (density_lags A).abs.const_mul C
  have he (n : ℕ) (t x : ℝ) {A : ℝ} (ht : t-D ≤ A) :
      gaussianPotential (truncPotential F n T) t x = packet A (truncPotential F n T) t x :=
    congrFun (rough_packet (hu n).smooth.continuous (hb T n).bound (hzn n) ht) x
  refine integral_limit (B := ∫ q, b (M-D) q ∂lags (M-D))
    (fun n => (gaussian_smooth (hu n)).continuous) (rough_continuous hc hB hz) ?_ φ ?_
  · intro t x
    simp_rw [he _ t x (le_refl (t-D)),rough_packet hc hB hz (le_refl (t-D))]
    exact tendsto_integral_of_dominated_convergence _ (fun n =>
      (lagSample_integrable (hu n) (t-D) t x).aestronglyMeasurable)
      (hi (t-D)) (fun n => ae_of_all _ (lagSample_bound (hb T n).bound t x))
      (ae_of_all _ (fun q => (h.tendsto_truncPotential T _ _).mul_const _))
  intro n p hp
  have hM : p.1 ≤ M := (le_abs_self _).trans (hm p hp)
  rw [he n _ _ (by linarith : p.1 - D ≤ M-D),← norm_eq_abs]
  exact norm_integral_le_of_norm_le (hi (M-D))
    (ae_of_all _ (lagSample_bound (hb T n).bound p.1 p.2))

/-- The weak solution is P ∗ ξ = −∂ₓ²(P ∗ W), where the inner convolution
is the ordinary causal Gaussian integral. There is no time restriction on φ. -/
public theorem causal_convolution (h : RealBump F f c) (T : ℝ) (φ : PlaneTest) :
    inducedDistribution (holderLimit (fun n => heatPotential F n T)) φ =
      -inducedDistribution (gaussianPotential (spatialPotential F T)) (PlaneTest.dx (PlaneTest.dx φ)) := by
  obtain ⟨C,_,hb⟩ := h.heat_holder_bound (p := 5/4) (by norm_num) (by norm_num)
  obtain ⟨_,_,hq⟩ := h.heat_limit_holder (p := 5/4) (by norm_num) (by norm_num)
  have ht := integral_limit (fun n => (h.smooth_heatPotential n T).continuous)
    (continuous_potential (by norm_num : (0:ℝ) < 2-5/4) (hq T)) (h.tendsto_heatPotential T)
    φ (fun n p _ => (hb T n).bound p.1 p.2)
  exact tendsto_nhds_unique (ht.congr fun n => dxx_truncation h n T φ)
    (convolved_limit h T _).neg

/-- Identification of the integrated coordinate for the prescribed singular
kernel P − K, in terms of actual integrals and distributional derivatives. -/
@[expose] public def CausalIntegration (d : Data) (K : Field) (T : ℝ) : Prop :=
  ∃ W : Field, Continuous W.uncurry ∧
    (∀ t, t-T ∉ Icc (-(log 2)⁻¹) 0 → ∀ x, W t x = 0) ∧
    (∀ φ : PlaneTest, d.noise φ = -inducedDistribution W (PlaneTest.dx (PlaneTest.dx φ))) ∧
    ∀ φ : PlaneTest,
      inducedDistribution (d.Q - kernelConv (kernelDx (kernelDx K)) W T) φ =
        -inducedDistribution (gaussianPotential W) (PlaneTest.dx (PlaneTest.dx φ))

public theorem causal_integration (h : RealBump F f c) (hK : Remainder K) (T : ℝ) :
    CausalIntegration (adjustedLimit F f c K T) K T := by
  refine ⟨spatialPotential F T,h.continuous_spatialPotential T,
    fun _ ht => h.spatialPotential_outside_band ht,h.noise_eq_neg_dxx T,fun φ => ?_⟩
  rw [adjustedLimit_eq_global h hK,add_sub_cancel_right]
  exact causal_convolution h T φ

end GPAM.Six
