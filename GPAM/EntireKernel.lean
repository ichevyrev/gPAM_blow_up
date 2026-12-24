module

public import GPAM.GlobalLimit
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Derivatives of the convolution with the entire smooth heat remainder

A list of coordinate directions records any mixed derivative, including
the empty list for the function itself. Localisation enters only to
differentiate. All estimates use the original kernel and are uniform
on the entire cylinder.
-/

@[expose] public section
noncomputable section

open Real Set Filter Topology MeasureTheory
open scoped ContDiff
namespace GPAM.Six
open Negative

/-- Coordinate directions on the space-time cover. -/
inductive Axis where
  | time
  | space

/-- Ordered partial derivatives, with the outermost derivative first. -/
def mixed : List Axis → Field → Field
  | [], K => K
  | .time :: q, K => kernelDt (mixed q K)
  | .space :: q, K => kernelDx (mixed q K)

/-- The bounded-derivative hypothesis on the smooth remainder in §3. -/
def BoundedPartials (K : Field) : Prop :=
  ∀ q : List Axis, ∃ B : ℝ, 0 < B ∧ ∀ t x, |mixed q K t x| ≤ B

variable {F f c : ℝ → ℝ} {K L u : Field} {T S B M : ℝ}

theorem mixed_agree (he : ∀ s < S, L s = K s) (q : List Axis) :
    ∀ s < S, mixed q L s = mixed q K s := by
  induction q with
  | nil => exact he
  | cons a q ih =>
    intro s hs
    cases a with
    | space => simp only [mixed, kernelDx, ih s hs]
    | time =>
      funext x
      have hh : (fun t => mixed q L t x) =ᶠ[𝓝 s] (fun t => mixed q K t x) := by
        filter_upwards [gt_mem_nhds hs] with t ht
        rw [ih t ht]
      exact hh.deriv_eq

theorem conv_agree (he : ∀ s < S-T+(log 2)⁻¹, L s = K s)
    (u : Field) : ∀ t < S, kernelConv L u T t = kernelConv K u T t := by
  intro t ht
  refine funext fun x => setIntegral_congr_fun compact_sourceBand.measurableSet fun p hp => ?_
  rw [he _ (by linarith [hp.1.1])]

theorem band_mixed (hL : BandKernel L) (q : List Axis) : BandKernel (mixed q L) := by
  induction q with
  | nil => exact hL
  | cons a q ih => cases a with
    | time => exact ih.dt
    | space => exact ih.dx

theorem band_conv_mixed (hL : BandKernel L) (hu : Continuous u.uncurry)
    (T : ℝ) (q : List Axis) :
    mixed q (kernelConv L u T) = kernelConv (mixed q L) u T := by
  induction q with
  | nil => rfl
  | cons a q ih =>
    cases a with
    | time =>
      rw [mixed, ih, mixed]
      exact funext fun t => funext fun x => ((band_mixed hL q).conv_dt hu T t x).deriv
    | space =>
      rw [mixed, ih, mixed]
      exact funext fun t => (band_mixed hL q).conv_dx_eq hu T t

theorem Remainder.conv_mixed (hK : Remainder K) (hu : Continuous u.uncurry)
    (T : ℝ) (q : List Axis) :
    mixed q (kernelConv K u T) = kernelConv (mixed q K) u T := by
  funext t
  obtain ⟨L,hL,_,he⟩ := hK.cut (t+1-T+(log 2)⁻¹)
  have he' : ∀ s < t+1-T+(log 2)⁻¹, L s = K s := fun s hs => he s hs.le
  rw [← mixed_agree (conv_agree he' u) q t (lt_add_one _), band_conv_mixed hL hu,
    conv_agree (mixed_agree he' q) u t (lt_add_one _)]

theorem Remainder.conv_noise (hK : Remainder K) (h : RealBump F f c) (n : ℕ) (T : ℝ) :
    kernelConv K (truncNoise f n T) T =
      -kernelConv (kernelDx (kernelDx K)) (truncPotential F n T) T := by
  funext t
  obtain ⟨L,hL,_,he⟩ := hK.cut (t+1-T+(log 2)⁻¹)
  have he' : ∀ s < t+1-T+(log 2)⁻¹, L s = K s := fun s hs => he s hs.le
  have hd : ∀ s < t+1-T+(log 2)⁻¹, kernelDx (kernelDx L) s = kernelDx (kernelDx K) s :=
    fun s hs => by simp only [kernelDx,he' s hs]
  rw [← conv_agree he' _ t (lt_add_one _), h.kernelConv_noise hL, Pi.neg_apply,
    conv_agree hd _ t (lt_add_one _), Pi.neg_apply]

theorem source_volume : volume.real sourceBand = 2 * π * (log 2)⁻¹ := by
  rw [Measure.real, Measure.volume_eq_prod, sourceBand, Measure.prod_prod,
    Real.volume_Icc, Real.volume_Icc, ENNReal.toReal_mul, zero_sub, neg_neg, sub_zero,
    ENNReal.toReal_ofReal (show 0 ≤ (log 2)⁻¹ by positivity),
    ENNReal.toReal_ofReal two_pi_pos.le, mul_comm]

theorem entire_conv_bound (hb : ∀ t x, |K t x| ≤ B) (hm : ∀ t x, |u t x| ≤ M)
    (T t x : ℝ) : |kernelConv K u T t x| ≤ 2 * π * (log 2)⁻¹ * B * M := by
  rw [← norm_eq_abs, kernelConv, ← source_volume]
  refine (norm_setIntegral_le_of_norm_le_const
    (μ := volume) (C := B*M)
    (f := fun p : ℝ × ℝ => K (t-(T+p.1)) (x-p.2) * u (T+p.1) p.2)
    compact_sourceBand.measure_lt_top (fun p _ => ?_)).trans_eq (by ring)
  rw [norm_eq_abs,abs_mul]
  exact mul_le_mul (hb _ _) (hm _ _) (abs_nonneg _) ((abs_nonneg _).trans (hb 0 0))

theorem Remainder.dx (h : Remainder K) : Remainder (kernelDx K) := by
  refine ⟨?_, fun t => periodic_real_deriv (h.periodic t),
    fun t ht => by simp [kernelDx, h.causal t ht]⟩
  have he : (kernelDx K).uncurry =
      fun p => fderiv ℝ K.uncurry p (0, 1) := by
    funext p
    have hd := (h.smooth.differentiable (by simp) p).hasFDerivAt
    have he : HasDerivAt (fun x => (p.1, x)) (0, 1) p.2 :=
      (hasDerivAt_const _ p.1).prodMk (hasDerivAt_id' p.2)
    exact (hd.comp_hasDerivAt p.2 he).deriv
  rw [he]
  exact (h.smooth.fderiv_right (by simp)).clm_apply contDiff_const

theorem mixed_append (q r : List Axis) (K : Field) :
    mixed (q ++ r) K = mixed q (mixed r K) := by
  induction q with
  | nil => rfl
  | cons a q ih => cases a <;> simp only [List.cons_append,mixed,ih]

theorem BoundedPartials.dx (h : BoundedPartials K) : BoundedPartials (kernelDx K) := by
  intro q
  have hq := h (q ++ [.space])
  simp only [mixed_append q [.space] K,mixed] at hq
  exact hq

theorem mixed_neg (q : List Axis) (u : Field) :
    mixed q (-u) = -mixed q u := by
  induction q with
  | nil => rfl
  | cons a q ih =>
    cases a <;> funext t x <;>
      simp only [mixed,ih,kernelDt,kernelDx,Pi.neg_apply,deriv.fun_neg,deriv.neg]

/-- §3, the exact operator norm estimate after two spatial integrations by
parts. B and M may be any majorants of the two indicated suprema. -/
theorem Remainder.mixed_noise_difference (hK : Remainder K) (h : RealBump F f c)
    (q : List Axis) (hb : ∀ t x, |mixed q (kernelDx (kernelDx K)) t x| ≤ B)
    (T : ℝ) (n m : ℕ) (hm : ∀ t x, |(truncPotential F n T - truncPotential F m T) t x| ≤ M)
    (t x : ℝ) :
    |mixed q (kernelConv K (truncNoise f n T - truncNoise f m T) T) t x| ≤
      2 * π * (log 2)⁻¹ * B * M := by
  have hn := (h.smooth_truncPotential n T).continuous
  have hM := (h.smooth_truncPotential m T).continuous
  have hu : Continuous (truncPotential F n T - truncPotential F m T).uncurry := hn.sub hM
  rw [kernelConv_sub hK.smooth.continuous (h.smooth_truncNoise n T).continuous
    (h.smooth_truncNoise m T).continuous, hK.conv_noise h, hK.conv_noise h,
    neg_sub_neg, ← neg_sub, ← kernelConv_sub hK.dx.dx.smooth.continuous hn hM, mixed_neg,
    hK.dx.dx.conv_mixed hu, Pi.neg_apply, Pi.neg_apply,abs_neg]
  exact entire_conv_bound hb hm T t x

theorem Remainder.mixed_noise_cauchy (hK : Remainder K) (hk : BoundedPartials K)
    (h : RealBump F f c) (q : List Axis) {ε : ℝ} (he : 0 < ε) :
    ∃ J : ℕ, ∀ T, ∀ m ≥ J, ∀ n ≥ J, ∀ t x,
      |mixed q (kernelConv K (truncNoise f n T - truncNoise f m T) T) t x| ≤ ε := by
  obtain ⟨B,hB,hb⟩ := hk.dx.dx q
  have hp : 0 < 2 * π * (log 2)⁻¹ * B := by positivity
  obtain ⟨J,hJ⟩ := h.holder_truncPotential_cauchy (p := 5/4)
    (by norm_num) (by norm_num) (div_pos he hp)
  refine ⟨J, fun T m hm n hn t x => ?_⟩
  exact (hK.mixed_noise_difference h q hb T n m (hJ T m hm n hn).bound t x).trans_eq
    (mul_div_cancel₀ _ hp.ne')

theorem Remainder.conv_bounds (hK : Remainder K) (hk : BoundedPartials K) :
    ∃ C : ℝ, 0 < C ∧ ∀ {u : Field} {M : ℝ}, 0 < M → Continuous u.uncurry →
      (∀ t x, |u t x| ≤ M) → ∀ T, DerivativeBound (kernelConv K u T) (C * M) ∧
        ∀ t x, |kernelConv K u T t x| ≤ C * M := by
  obtain ⟨A,hA,ha⟩ := hk []
  obtain ⟨B,hB,hb⟩ := hk [.time]
  obtain ⟨C,hC,hc⟩ := hk [.space]
  obtain ⟨D,hD,hd⟩ := hk [.space,.space]
  let E := A+B+C+D
  refine ⟨2 * π * (log 2)⁻¹ * E, by unfold E; positivity, ?_⟩
  intro u M hM hu hm T
  have hbound (q : List Axis) (h : ∀ t x, |mixed q K t x| ≤ E) (t x : ℝ) :
      |mixed q (kernelConv K u T) t x| ≤ 2 * π * (log 2)⁻¹ * E * M := by
    rw [hK.conv_mixed hu]
    exact entire_conv_bound h hm T t x
  have hs := smooth_kernelConv hK.smooth hu T
  have ht (x : ℝ) : ContDiff ℝ ∞ (fun t => kernelConv K u T t x) :=
    hs.comp (contDiff_id.prodMk contDiff_const)
  have hx (t : ℝ) : ContDiff ℝ ∞ (kernelConv K u T t) :=
    hs.comp (contDiff_const.prodMk contDiff_id)
  exact ⟨⟨hs.continuous,fun x => (ht x).differentiable (by simp),fun t => (hx t).of_le (by simp),
    hbound [.time] (fun t x => (hb t x).trans (by unfold E; linarith)),
    hbound [.space] (fun t x => (hc t x).trans (by unfold E; linarith)),
    hbound [.space,.space] (fun t x => (hd t x).trans (by unfold E; linarith))⟩,
    hbound [] (fun t x => (ha t x).trans (by unfold E; linarith))⟩

end GPAM.Six
