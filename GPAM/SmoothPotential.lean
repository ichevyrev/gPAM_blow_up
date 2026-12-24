module

public import GPAM.Causality
public import GPAM.HolderHeat

/-! # Smoothness of the causal heat potential for finite truncations

At fixed dyadic scale all moments of the Fourier coefficients are summable.
A time derivative replaces the amplitude by its derivative and a space derivative
raises the frequency power by one. This also accounts for the zero mode. -/

@[expose] public section
noncomputable section

open Real Filter
open scoped ContDiff

namespace GPAM
namespace Heat

variable {F f c a : ℝ → ℝ}

private theorem term_majorant (h : RealBump F f c) (ha : ContDiff ℝ ∞ a)
    (hc : HasCompactSupport a) (j l : ℕ) :
    ∃ b : ℤ → ℝ, Summable b ∧ ∀ m t x, ‖term F a j l m t x‖ ≤ b m := by
  obtain ⟨A, hA⟩ := hc.exists_bound_of_continuous ha.continuous
  obtain ⟨B, hB⟩ := hc.deriv.exists_bound_of_continuous (ha.continuous_deriv (by simp))
  have h₀ : ∀ s, |a s| ≤ max A B := fun s => (hA s).trans (le_max_left ..)
  have h₁ : ∀ s, |deriv a s| ≤ max A B := fun s => (hB s).trans (le_max_right ..)
  refine ⟨_, (coeff_moment (smooth_base h) (periodic_base F) l).mul_left
    (max A B * ((2 : ℝ)^j)^l), ?_⟩
  intro m t x
  have hadj := adjustment_bound h₀ h₁ (frequency_bound j m) (by decide : 0 ≤ 2) t
  rw [pow_zero, mul_one] at hadj
  rw [term, Real.norm_eq_abs, abs_mul]
  refine (mul_le_mul hadj (spatial_bound ..) (abs_nonneg _) ((abs_nonneg _).trans hadj)).trans_eq ?_
  rw [frequency, abs_mul, abs_of_pos (by positivity : 0 < (2 : ℝ)^j), mul_pow]
  ring

private def dt : ℝ →L[ℝ] (ℝ × ℝ →L[ℝ] ℝ) :=
  ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) ℝ (ContinuousLinearMap.fst ℝ ℝ ℝ)

private def dx : ℝ →L[ℝ] (ℝ × ℝ →L[ℝ] ℝ) :=
  ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) ℝ (ContinuousLinearMap.snd ℝ ℝ ℝ)

private theorem term_joint (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a)
    (F : ℝ → ℝ) (j l : ℕ) (m : ℤ) (z : ℝ × ℝ) :
    HasFDerivAt (fun w : ℝ × ℝ => term F a j l m w.1 w.2)
      (dt (term F (deriv a) j l m z.1 z.2) + dx (term F a j (l+1) m z.1 z.2)) z := by
  have ht := (adjustment_deriv ha hc (frequency j m) z.1).hasFDerivAt.comp z hasFDerivAt_fst
  have hx := (spatial_deriv (coeff (base F) m) (frequency j m) l z.2).hasFDerivAt.comp z
    hasFDerivAt_snd
  convert ht.mul hx using 1
  · rfl
  apply ContinuousLinearMap.ext
  intro w
  simp [dt, dx, term]
  ring

private theorem part_joint (h : RealBump F f c) (ha : ContDiff ℝ ∞ a)
    (hc : HasCompactSupport a) (j l : ℕ) (z : ℝ × ℝ) :
    HasFDerivAt (part F a j l).uncurry
      (dt (part F (deriv a) j l z.1 z.2) + dx (part F a j (l+1) z.1 z.2)) z := by
  obtain ⟨b, hb, hbt⟩ := term_majorant h (contDiff_infty_iff_deriv.mp ha).2 hc.deriv j l
  obtain ⟨d, hd, hdx⟩ := term_majorant h ha hc j (l+1)
  obtain ⟨e, he, he₀⟩ := term_majorant h ha hc j l
  have hs := ((Summable.of_norm_bounded hb (fun m => hbt m z.1 z.2)).hasSum.mapL dt).add
    ((Summable.of_norm_bounded hd (fun m => hdx m z.1 z.2)).hasSum.mapL dx)
  convert hasFDerivAt_tsum ((hb.mul_left ‖dt‖).add (hd.mul_left ‖dx‖))
    (term_joint ha hc F j l) ?_ (Summable.of_norm_bounded he (fun m => he₀ m z.1 z.2)) z using 1
  · rfl
  · exact hs.tsum_eq.symm
  intro m w
  exact (norm_add_le ..).trans (add_le_add
    ((dt.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hbt m w.1 w.2) (norm_nonneg _)))
    ((dx.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hdx m w.1 w.2) (norm_nonneg _))))

theorem smooth_part (h : RealBump F f c) (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a)
    (j l : ℕ) : ContDiff ℝ ∞ (part F a j l).uncurry := by
  apply contDiff_infty.mpr
  intro n
  induction n generalizing a l with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    exact continuous_iff_continuousAt.mpr fun z => (part_joint h ha hc j l z).continuousAt
  | succ n ih =>
    have hd : fderiv ℝ (part F a j l).uncurry =
        dt ∘ (part F (deriv a) j l).uncurry + dx ∘ (part F a j (l+1)).uncurry :=
      funext fun z => (part_joint h ha hc j l z).fderiv
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv, hd]
    exact ⟨fun z => (part_joint h ha hc j l z).differentiableAt, by simp,
      (dt.contDiff.comp (ih (contDiff_infty_iff_deriv.mp ha).2 hc.deriv l)).add
        (dx.contDiff.comp (ih ha hc (l+1)))⟩

end Heat

theorem RealBump.smooth_heatPotential {F f c : ℝ → ℝ} (h : RealBump F f c) (N : ℕ) (T : ℝ) :
    ContDiff ℝ ∞ (heatPotential F N T).uncurry := by
  obtain ⟨_, _, hc⟩ := Heat.control_exists
  refine (h.smooth_truncPotential N T).add ?_
  change ContDiff ℝ ∞ (fun z : ℝ × ℝ => ∑ j ∈ Finset.Icc 2 N, Heat.component F T j z.1 z.2)
  apply ContDiff.sum
  intro j hj
  have ha := hc j (Finset.mem_Icc.mp hj).1 T
  exact Heat.smooth_part h ha.smooth ha.compact j 0

namespace RealBump

variable {F f c : ℝ → ℝ} (h : RealBump F f c)
include h

end RealBump

end GPAM
