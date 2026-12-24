module

public import GPAM.PaperEstimates
public import GPAM.SpatialSchauder
public import GPAM.SpatialProduct
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-! The two exact single-wave rates of §3.2 and convergence in the actual
L∞ space of the normalized spatial test coordinates. -/

@[expose] public section
noncomputable section

open Real MeasureTheory Filter Topology
open scoped ContDiff
namespace GPAM

theorem RealBump.spatial_term_rates {F f c : ℝ → ℝ} {β : ℝ} (h : RealBump F f c)
    (hb : 1 < β) (hb' : β < 4/3) :
    ∃ B D : ℝ, 0 < B ∧ 0 < D ∧ ∀ j : ℕ, 2 ≤ j → ∀ T : ℝ,
      let n := (2 : ℝ)^j
      SpatialBound (noiseTerm f T j) (-β) (B * n^(1-β) * log n^2) ∧
      SpatialBound (zTerm F f c T j) (2-2*β) (D * n^(2-2*β) * log n^4) := by
  have hz : (∫ x in (0:ℝ)..2*π, per f x) = 0 :=
    (intervalIntegral.integral_congr (fun _ hx => per_eqOn h.support_f hx)).trans h.integral_f
  obtain ⟨A,hA,ha⟩ := modeCoeff_log_bound (k:=1) zero_lt_one 0
  obtain ⟨B,hB,hb₀⟩ := mean_zero_spatial (per_periodic f) (per_smooth h.support_f h.smooth_f) hz
  obtain ⟨D,hD,hd₀⟩ := mean_zero_spatial (per_periodic (fun x => F x*f x-c x))
    h.smooth_per_Ff_sub_c h.integral_per_Ff_sub_c
  refine ⟨A*B,A^2*D,by positivity,by positivity,fun j hj T => ?_⟩
  let n := (2 : ℝ)^j
  have hn : 0 < n := by positivity
  have ham (t : ℝ) : |modeCoeff 1 j T t| ≤ A * n * log n^2 := by
    simpa [n] using ha j hj T t
  have hf (w : ℝ) (g φ : ℝ → ℝ) (δ y : ℝ) :
      |spatialPair (fun x => w * g x) φ δ y| = |w| * |spatialPair g φ δ y| := by
    simp only [spatialPair,mul_assoc,integral_const_mul,abs_mul]
  constructor
  · intro t φ hφ δ hd _ y
    obtain ⟨hle,hh⟩ := hb₀ n δ hn hd y φ hφ
    have hu := hle.trans (mul_le_mul_of_nonneg_left (hh β (by linarith) (by linarith)) hB.le)
    unfold noiseTerm
    rw [hf]
    refine (mul_le_mul (ham t) hu (abs_nonneg _) (by positivity)).trans_eq ?_
    change _ = A * B * n^(1-β) * log n^2 * δ^(-β)
    rw [mul_rpow hd.le hn.le, sub_eq_add_neg, rpow_add hn, rpow_one]
    ring
  intro t φ hφ δ hd _ y
  obtain ⟨hle,hh⟩ := hd₀ n δ hn hd y φ hφ
  have hu := hle.trans (mul_le_mul_of_nonneg_left
    (hh (2*β-2) (by linarith) (by linarith)) hD.le)
  rw [neg_sub,mul_rpow hd.le hn.le] at hu
  have hv : |modeCoeff 1 j T t ^ 2 / n ^ 2| ≤ A^2 * log n^4 := by
    rw [abs_div,abs_of_pos (sq_pos_of_pos hn),← pow_abs,div_le_iff₀ (sq_pos_of_pos hn)]
    exact (pow_le_pow_left₀ (abs_nonneg _) (ham t) 2).trans_eq (by ring)
  unfold zTerm
  rw [hf]
  exact (mul_le_mul hv hu (abs_nonneg _) (by positivity)).trans_eq (by dsimp [n]; ring)

open Negative TimeRegular

/-- The spatial endpoint fails even with a common exceptional null set. -/
theorem SpatialDriver.not_spatialLinfty {ξ : PlaneDistribution} {u : Field} {T : ℝ}
    (h : SpatialDriver ξ u T) : ¬ SpatialLinfty u (-1) := by
  rintro ⟨V,hV,hv⟩
  have he := hV.eLpNorm_lt_top
  rw [eLpNorm_exponent_top hV.aestronglyMeasurable] at he
  obtain ⟨C,hC⟩ := eLpNormEssSup_lt_top_iff_isBoundedUnder.mp he
  apply h.endpoint C
  change ∀ᵐ t : ℝ, ‖V t‖₊ ≤ C at hC
  filter_upwards [hC] with t ht φ hφ δ hd h₁ y
  let i : Test := (⟨φ,hφ⟩,⟨δ,hd,h₁⟩,y)
  have he' := (lp.norm_apply_le_norm ENNReal.top_ne_zero (V t) i).trans
    (show ‖V t‖ ≤ (C : ℝ) from ht)
  rw [hv, tested, norm_eq_abs, abs_div, abs_of_pos (rpow_pos_of_pos i.2.1.property.1 _)] at he'
  exact (div_le_iff₀ (rpow_pos_of_pos hd _)).mp he'

/-- All representatives carry the same spatial test normalization. Convergence
is in Mathlib's L∞ of ℓ∞, with Lebesgue measure on the time axis. -/
def SpatialTendsto (u : ℕ → Field) (v : Field) (σ : ℝ) : Prop :=
  ∃ (U : ℕ → ℝ → lp (fun _ : Test => ℝ) ⊤) (V : ℝ → lp (fun _ : Test => ℝ) ⊤)
    (hU : ∀ n, MemLp (U n) ⊤ volume) (hV : MemLp V ⊤ volume),
    (∀ n t i, U n t i = tested σ (u n) t i) ∧ (∀ t i, V t i = tested σ v t i) ∧
    Tendsto (fun n => (hU n).toLp (U n)) atTop (𝓝 (hV.toLp V))

namespace Six

private theorem spatial_tendsto {u : ℕ → Field} {v : Field} {σ B : ℝ} (hσ : σ ≤ 0)
    (hs : ∀ n, BandKernel (u n)) (hB : 0 < B) (hb : ∀ n, SpatialBound (u n) σ B)
    (hv : SpatialLinfty v σ) (he : ∀ t, ∀ᶠ n in atTop, u n t = v t)
    (hc : ∀ ε : ℝ, 0 < ε → ∃ J : ℕ, ∀ n ≥ J, SpatialBound (u n - v) σ ε) :
    SpatialTendsto u v σ := by
  choose U hU hU' using fun n => band_spatialLinfty (hs n) hσ hB (hb n)
  obtain ⟨V,hV,hV'⟩ := hv
  refine ⟨U,V,hU,hV,hU',hV',Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  obtain ⟨J,hJ⟩ := hc _ (half_pos hε)
  filter_upwards [eventually_ge_atTop J] with n hn
  have hh (t : ℝ) : ‖(U n - V) t‖ ≤ ε/2 := by
    refine lp.norm_le_of_forall_le (half_pos hε).le fun i => ?_
    change ‖U n t i - V t i‖ ≤ _
    rw [hU',hV',tested,tested,← sub_div,norm_eq_abs,abs_div,
      abs_of_pos (rpow_pos_of_pos i.2.1.property.1 _),
      div_le_iff₀ (rpow_pos_of_pos i.2.1.property.1 _)]
    obtain ⟨m,hm⟩ := (he t).exists
    have hu := hJ n hn t _ i.1.property _ i.2.1.property.1 i.2.1.property.2 i.2.2
    rw [Pi.sub_apply,← hm] at hu
    rw [← hm,← spatialPair_sub (hs n).smooth.continuous (hs m).smooth.continuous
      i.1.property i.2.1.property.1]
    exact hu
  rw [dist_eq_norm, ← (hU n).toLp_sub hV, Lp.norm_toLp,
    eLpNorm_exponent_top ((hU n).sub hV).aestronglyMeasurable]
  exact ((ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (eLpNormEssSup_le_of_ae_bound (ae_of_all _ hh))).trans_eq
    (ENNReal.toReal_ofReal (half_pos hε).le)).trans_lt (half_lt_self hε)

variable {F f c : ℝ → ℝ} {β : ℝ} {K : Field}

/-- The two L∞ convergences in Proposition 3.2. -/
theorem spatial_limits (h : RealBump F f c) (hK : Remainder K) (hk : BoundedPartials K)
    (T : ℝ) (hb : 1 < β) (hb' : β < 4/3) :
    SpatialTendsto (fun n => truncNoise f n T) (noise f T) (-β) ∧
    SpatialTendsto (fun n => truncZ F f c n T)
      (spatialPotential F T * noise f T - counterterm c T) (2-2*β) := by
  have H := spatial_estimates h hK hk T hb hb'
  obtain ⟨B,hB,hb₀⟩ := h.spatial_bounds hb hb'
  constructor
  · refine spatial_tendsto (by linarith) (fun n => (h.truncation_bandKernels n T).1)
      hB (fun n => (hb₀ T n).1) H.driver (fun t => (h.stable_slice T t).mono
        fun _ h' => h'.1) (fun ε he => ?_)
    obtain ⟨J,hJ⟩ := H.convergence ε he
    exact ⟨J,fun n hn => (hJ n hn).1⟩
  · refine spatial_tendsto (by linarith) ?_ hB (fun n => (hb₀ T n).2)
      H.energy (fun t => (h.stable_slice T t).mono fun _ h' => h'.2.2) (fun ε he => ?_)
    · intro n
      obtain ⟨hx,hw,hc⟩ := h.truncation_bandKernels n T
      rw [show truncZ F f c n T = truncPotential F n T * truncNoise f n T -
        truncCounterterm c n T from funext fun t => funext (h.truncZ_eq n T t)]
      exact (hw.mul hx).sub hc
    obtain ⟨J,hJ⟩ := H.convergence ε he
    exact ⟨J,fun n hn => (hJ n hn).2.1⟩

/-- The uncentred L∞ limit used to identify the product in Proposition 4.1. -/
theorem SpatialProduct.tendsto {T : ℝ} (H : SpatialProduct F f c K T β)
    (h : RealBump F f c) (hK : Remainder K) (hk : BoundedPartials K)
    (hb : 1 < β) (hb' : β < 4/3) :
    SpatialTendsto (fun n => adjustedProduct F f c K n T) (productField F f c K T) (-β) := by
  obtain ⟨B,hB,hb₀⟩ := product_spatial_bounds h hK hk hb hb'
  exact spatial_tendsto (by linarith) (fun n => product_band h hK n T) hB (hb₀ T)
    H.regular (product_stable_slice h hK T) H.convergence

/-- Supremum in time of the spatial Hölder norm. -/
def HolderSpatialTendsto (u : ℕ → Field) (v : Field) (α : ℝ) : Prop :=
  ∃ (U : ℕ → ℝ → lp (fun _ : ℝ ⊕ ℝ × ℝ => ℝ) ⊤)
    (V : ℝ → lp (fun _ : ℝ ⊕ ℝ × ℝ => ℝ) ⊤)
    (hU : ∀ n, MemLp (U n) ⊤ volume) (hV : MemLp V ⊤ volume),
    (∀ n t i, U n t i = observed α (u n) t i) ∧ (∀ t i, V t i = observed α v t i) ∧
    Tendsto (fun n => (hU n).toLp (U n)) atTop (𝓝 (hV.toLp V))

private theorem observed_memLp {u v : Field} {α B C : ℝ}
    (hu : ParabolicHolder u α B) (hv : ParabolicHolder v α C)
    (hd : ∀ t x, HasDerivAt (fun s => u s x) (v t x) t) :
    ∃ U : ℝ → lp (fun _ : ℝ ⊕ ℝ × ℝ => ℝ) ⊤, MemLp U ⊤ volume ∧
      ∀ t i, U t i = observed α u t i := by
  let U (t : ℝ) : lp (fun _ : ℝ ⊕ ℝ × ℝ => ℝ) ⊤ :=
    ⟨observed α u t,memℓp_infty ⟨B,by rintro _ ⟨i,rfl⟩; exact observed_bound hu t i⟩⟩
  have hB := (abs_nonneg _).trans (hu.bound 0 0)
  have hC := (abs_nonneg _).trans (hv.bound 0 0)
  have hl : LipschitzWith ⟨C,hC⟩ U := by
    refine LipschitzWith.of_dist_le_mul fun t s => ?_
    rw [dist_eq_norm,Real.dist_eq]
    change _ ≤ C * |t-s|
    refine lp.norm_le_of_forall_le (by positivity) fun i => ?_
    have he (r : ℝ) := observed_deriv (α := α) hd r i
    exact abs_sub_le_of_bounded_deriv (fun r => (he r).differentiableAt)
      (fun r => by rw [(he r).deriv]; exact observed_bound hv r i) t s
  exact ⟨U,memLp_top_of_bound hl.continuous.aestronglyMeasurable B
    (.of_forall fun t => lp.norm_le_of_forall_le hB (observed_bound hu t)),fun _ _ => rfl⟩

/-- The spatial Hölder convergence of the potential after Proposition 3.2. -/
theorem potential_spatial_limit (h : RealBump F f c) (hK : Remainder K) (hk : BoundedPartials K)
    (T : ℝ) (hb : 1 < β) (hb' : β < 4/3) :
    HolderSpatialTendsto (fun n => adjustedPotential F f K n T)
      (adjustedLimit F f c K T).Q (2-β) := by
  let Q := fun n => adjustedPotential F f K n T
  let q := (adjustedLimit F f c K T).Q
  have hw := primitive_convergence h T hb hb'
  obtain ⟨hd,hwd⟩ := primitive_dt_convergence h T hb hb'
  have hy := difference_convergence h hK hk T hb hb'
  have hc : HolderConvergence Q q (2-β) := by
    simpa only [Q,q,smoothDifference,sub_add_cancel] using hy.value.add hw
  obtain ⟨B,_,hB⟩ := hc.bounded
  obtain ⟨C,_,hC⟩ := (hy.dt.add hwd).bounded
  have he (n : ℕ) (t x : ℝ) :
      HasDerivAt (fun s => Q n s x)
        ((kernelDt (smoothDifference F f K T n) + kernelDt (truncPotential F n T)) t x) t := by
    have H (a : Field) (hs : ContDiff ℝ ∞ a.uncurry) :
        HasDerivAt (fun s => a s x) (kernelDt a t x) t :=
      ((hs.differentiable (by simp)).comp
        (differentiable_id.prodMk (differentiable_const x)) t).hasDerivAt
    have H' := (H _ (smooth_difference h hK T n)).fun_add (H _ (h.smooth_truncPotential n T))
    simpa only [Q,Pi.add_apply,Pi.sub_apply,smoothDifference,sub_add_cancel] using H'
  choose U hU hU' using fun n => observed_memLp (hB n) (hC n) (he n)
  obtain ⟨_,_,hq⟩ := hc.limit_bound
  obtain ⟨_,_,hdq⟩ := (hy.dt.add hwd).limit_bound
  obtain ⟨V,hV,hV'⟩ := observed_memLp hq hdq (fun t x => by
    simpa only [q,Pi.add_apply,Pi.sub_apply,sub_add_cancel] using (hy.time t x).fun_add (hd t x))
  refine ⟨U,V,hU,hV,hU',hV',Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  filter_upwards [hc.close _ (half_pos hε)] with n hn
  have hh (t : ℝ) : ‖(U n - V) t‖ ≤ ε/2 := by
    refine lp.norm_le_of_forall_le (half_pos hε).le fun i => ?_
    change ‖U n t i - V t i‖ ≤ _
    rw [norm_eq_abs,hU',hV']
    have hi := observed_bound hn t i
    rcases i with x | ⟨x,y⟩
    · exact hi
    simp only [observed,Pi.sub_apply,← sub_div] at hi ⊢
    rw [sub_sub_sub_comm]
    exact hi
  rw [dist_eq_norm, ← (hU n).toLp_sub hV, Lp.norm_toLp,
    eLpNorm_exponent_top ((hU n).sub hV).aestronglyMeasurable]
  exact ((ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (eLpNormEssSup_le_of_ae_bound (ae_of_all _ hh))).trans_eq
    (ENNReal.toReal_ofReal (half_pos hε).le)).trans_lt (half_lt_self hε)

end Six
end GPAM
