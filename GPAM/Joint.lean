module

public import GPAM.Correction
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! Joint derivatives of a layer. Differentiating in time changes its
amplitude, while differentiating in space increments its frequency power. -/

@[expose] public section
noncomputable section

open Real Filter Topology Set
open scoped ContDiff
namespace GPAM

def jointLayer (f a : ℝ → ℝ) (j k : ℕ) (z : ℝ × ℝ) : ℂ :=
  layer f a j k z.1 z.2

private def dt : ℂ →L[ℝ] (ℝ × ℝ →L[ℝ] ℂ) :=
  ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) ℂ (ContinuousLinearMap.fst ℝ ℝ ℝ)

private def dx : ℂ →L[ℝ] (ℝ × ℝ →L[ℝ] ℂ) :=
  ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) ℂ (ContinuousLinearMap.snd ℝ ℝ ℝ)

variable {F f c a : ℝ → ℝ} {j : ℕ}

private theorem mode_joint (hj : 2 ≤ j) (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a)
    (f : ℝ → ℝ) (k : ℕ) (m : ℤ) (z : ℝ × ℝ) :
    HasFDerivAt (fun w : ℝ × ℝ => mode f a j k m w.1 w.2)
      (dt (mode f (deriv a) j k m z.1 z.2) + dx (mode f a j (k+1) m z.1 z.2)) z := by
  have ht := ((hasDerivAt_decayResponse_deriv ha hc (freq_ne_zero hj m) z.1).ofReal_comp.const_mul
    (coeff (shape f) m)).hasFDerivAt.comp z hasFDerivAt_fst
  have hx := (deriv_mode (freq j m) z.2).hasFDerivAt.comp z hasFDerivAt_snd
  convert (ht.mul hx).mul_const (((freq j m : ℂ) * Complex.I) ^ k) using 1
  · rfl
  apply ContinuousLinearMap.ext
  intro w
  simp [mode, dt, dx, Complex.real_smul, pow_succ]
  ring

private theorem layer_joint (h : RealBump F f c) (hj : 2 ≤ j) (ha : ContDiff ℝ ∞ a)
    (hc : HasCompactSupport a) (k : ℕ) (z : ℝ × ℝ) :
    HasFDerivAt (jointLayer f a j k)
      (dt (jointLayer f (deriv a) j k z) + dx (jointLayer f a j (k+1) z)) z := by
  have hd := (contDiff_infty_iff_deriv.mp ha).2.continuous
  obtain ⟨b, hb, hbt⟩ := layer_majorant h hj hd hc.deriv k
  obtain ⟨d, hd', hdx⟩ := layer_majorant h hj ha.continuous hc (k+1)
  have hs := ((mode_summable h hj hd hc.deriv k z.1 z.2).hasSum.mapL dt).add
    ((mode_summable h hj ha.continuous hc (k+1) z.1 z.2).hasSum.mapL dx)
  convert hasFDerivAt_tsum ((hb.mul_left ‖dt‖).add (hd'.mul_left ‖dx‖))
    (mode_joint hj ha hc f k) ?_ (mode_summable h hj ha.continuous hc k z.1 z.2) z using 1
  · rfl
  · exact hs.tsum_eq.symm
  intro m w
  exact (norm_add_le ..).trans (add_le_add
    ((dt.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hbt m w.1 w.2) (norm_nonneg _)))
    ((dx.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hdx m w.1 w.2) (norm_nonneg _))))

private theorem fderiv_jointLayer (h : RealBump F f c) (hj : 2 ≤ j) (ha : ContDiff ℝ ∞ a)
    (hc : HasCompactSupport a) (k : ℕ) :
    fderiv ℝ (jointLayer f a j k) =
    dt ∘ jointLayer f (deriv a) j k + dx ∘ jointLayer f a j (k+1) :=
  funext fun z => (layer_joint h hj ha hc k z).fderiv

theorem contDiff_jointLayer (h : RealBump F f c) (hj : 2 ≤ j) (ha : ContDiff ℝ ∞ a)
    (hc : HasCompactSupport a) (k : ℕ) : ContDiff ℝ ∞ (jointLayer f a j k) := by
  apply contDiff_infty.mpr
  intro n
  induction n generalizing a k with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    exact continuous_iff_continuousAt.mpr fun z => (layer_joint h hj ha hc k z).continuousAt
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv, fderiv_jointLayer h hj ha hc]
    exact ⟨fun z => (layer_joint h hj ha hc k z).differentiableAt, by simp,
      (dt.contDiff.comp (ih (contDiff_infty_iff_deriv.mp ha).2 hc.deriv k)).add
        (dx.contDiff.comp (ih ha hc (k+1)))⟩

private theorem smooth_amplitude (hj : 2 ≤ j) (T : ℝ) (q : ℕ) :
    ContDiff ℝ ∞ (iteratedDeriv q (modeCoeff 2 j T)) ∧
    HasCompactSupport (iteratedDeriv q (modeCoeff 2 j T)) := by
  induction q with
  | zero =>
    rw [iteratedDeriv_zero]
    exact ⟨contDiff_modeCoeff (by decide) hj T, hasCompactSupport_modeCoeff (by decide) hj T⟩
  | succ q ih =>
    rw [iteratedDeriv_succ]
    exact ⟨(contDiff_infty_iff_deriv.mp ih.1).2, ih.2.deriv⟩

private def growth (j k q : ℕ) : ℝ :=
  ((2 : ℝ)^j)^k / (2 : ℝ)^j * (1 + log ((2 : ℝ)^j))^(2*q+2)

private theorem growth_mono {k k' q q' : ℕ} (j : ℕ) (hk : k ≤ k') (hq : q ≤ q') :
    growth j k q ≤ growth j k' q' := by
  have hn : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
  have hl := log_nonneg hn
  have hL : 1 ≤ 1 + log ((2 : ℝ)^j) := le_add_of_nonneg_right hl
  unfold growth
  gcongr

theorem jointLayer_bound (h : RealBump F f c) (n q k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, 2 ≤ j → ∀ (T : ℝ) (z : ℝ × ℝ),
      ‖iteratedFDeriv ℝ n (jointLayer f (iteratedDeriv q (modeCoeff 2 j T)) j k) z‖ ≤
        C * (((2 : ℝ)^j) ^ (k+n) / (2 : ℝ)^j * (1 + log ((2 : ℝ)^j))^(2*(q+n)+2)) := by
  induction n generalizing q k with
  | zero =>
    obtain ⟨M, hM, hle⟩ := modeCoeff_deriv_bound (by decide : 0 < 2) q
    let S := ∑' m : ℤ, |(m : ℝ)| ^ k * ‖coeff (shape f) m‖
    refine ⟨max 1 (4 * M * 2^k * S), zero_lt_one.trans_le (le_max_left ..), ?_⟩
    intro j hj T z
    have hl := log_nonneg (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := j))
    rw [norm_iteratedFDeriv_zero, Nat.add_zero, Nat.add_zero]
    refine (layer_estimate h hj (hle j hj T) k z.1 z.2).trans ?_
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))
    apply le_of_eq
    dsimp [S]
    rw [mul_pow]
    field_simp
  | succ n ih =>
    obtain ⟨A, hA, ht⟩ := ih (q+1) k
    obtain ⟨B, hB, hx⟩ := ih q (k+1)
    refine ⟨max 1 (‖dt‖ * A + ‖dx‖ * B), zero_lt_one.trans_le (le_max_left ..), ?_⟩
    intro j hj T z
    obtain ⟨ha,hc⟩ := smooth_amplitude hj T q
    have hd := (contDiff_infty_iff_deriv.mp ha).2
    have h₁ := contDiff_jointLayer h hj hd hc.deriv k
    have h₂ := contDiff_jointLayer h hj ha hc (k+1)
    have ht' := ht j hj T z
    rw [iteratedDeriv_succ] at ht'
    have hdt := (dt.norm_iteratedFDeriv_comp_left (x := z) h₁.contDiffAt
      (by simp : (n : ℕ∞ω) ≤ ∞)).trans (mul_le_mul_of_nonneg_left ht' (norm_nonneg _))
    have hdx := (dx.norm_iteratedFDeriv_comp_left (x := z) h₂.contDiffAt
      (by simp : (n : ℕ∞ω) ≤ ∞)).trans
        (mul_le_mul_of_nonneg_left (hx j hj T z) (norm_nonneg _))
    rw [← norm_iteratedFDeriv_fderiv, fderiv_jointLayer h hj ha hc, iteratedFDeriv_add_apply
      (contDiff_infty.mp (dt.contDiff.comp h₁) n).contDiffAt
      (contDiff_infty.mp (dx.contDiff.comp h₂) n).contDiffAt]
    have hl := log_nonneg (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := j))
    refine (norm_add_le ..).trans ((add_le_add hdt hdx).trans ?_)
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))
    rw [add_mul, ← mul_assoc ‖dt‖ A, ← mul_assoc ‖dx‖ B]
    exact add_le_add
      (mul_le_mul_of_nonneg_left
        (growth_mono (k := k+n) (q := q+1+n) (k' := k+(n+1)) (q' := q+(n+1))
          j (by omega) (by omega)) (by positivity))
      (mul_le_mul_of_nonneg_left
        (growth_mono (k := k+1+n) (q := q+n) (k' := k+(n+1)) (q' := q+(n+1))
          j (by omega) (by omega)) (by positivity))

end GPAM
