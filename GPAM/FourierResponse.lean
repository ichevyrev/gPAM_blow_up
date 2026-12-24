module

public import GPAM.Response
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The definition of Hₖ in §2.2 includes the zero mode. The modes in the
correction itself have nonzero frequency. -/

public section
noncomputable section

open Real Set MeasureTheory Filter Topology
open scoped ContDiff
namespace GPAM

variable {a : ℝ → ℝ} {t B : ℝ}

private theorem zero_mode (h : ∀ s < B, a s = 0) (ht : B < t) :
    decayResponse a 0 t = ∫ s in B..t, a s := by
  simp only [decayResponse,zero_pow (by decide : (2:ℕ) ≠ 0),neg_zero,zero_mul,exp_zero,mul_one]
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
    measurableSet_Ioi (s := Ioc 0 (t-B)) Ioc_subset_Ioi_self ?_,
    ← intervalIntegral.integral_of_le (sub_nonneg.mpr ht.le),
    intervalIntegral.integral_comp_sub_left, sub_sub_cancel, sub_zero]
  intro s hs
  exact h _ (by have := lt_of_not_ge (fun he => hs.2 ⟨hs.1,he⟩); linarith)

/-- Differentiation and the Fourier mode equation, including k = 0. -/
theorem fourier_response (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a) (k t : ℝ) :
    HasDerivAt (decayResponse a k) (decayResponse (deriv a) k t) t ∧
    decayResponse (deriv a) k t = a t - k ^ 2 * decayResponse a k t := by
  by_cases hk : k ≠ 0
  · exact ⟨hasDerivAt_decayResponse_deriv ha hc hk t,decayResponse_deriv_eq ha hc hk t⟩
  rw [not_ne_iff.mp hk]
  obtain ⟨B,hB⟩ := (show IsCompact (tsupport a) from hc).bddBelow
  let L := min B t - 1
  have ht : L < t := by unfold L; linarith [min_le_right B t]
  have hL : L < B := by unfold L; linarith [min_le_left B t]
  have hz (s) (hs : s < B) : a s = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hm => hs.not_ge (hB hm))
  have hd (s) (hs : s < L) : deriv a s = 0 := by
    have he : a =ᶠ[𝓝 s] fun _ => 0 :=
      (gt_mem_nhds (hs.trans hL)).mono fun u hu => hz u hu
    rw [he.deriv_eq,deriv_const']
  have hi : decayResponse (deriv a) 0 t = a t := by
    obtain ⟨hd',hs⟩ := contDiff_infty_iff_deriv.mp ha
    rw [zero_mode hd ht, intervalIntegral.integral_deriv_eq_sub
      (fun x _ => hd' x) (hs.continuous.intervalIntegrable _ _), hz _ hL,sub_zero]
  rw [hi]
  refine ⟨?_,by simp⟩
  have he : decayResponse a 0 =ᶠ[𝓝 t] fun u => ∫ s in L..u, a s :=
    (lt_mem_nhds ht).mono fun u hu => zero_mode (fun s hs => hz s (hs.trans hL)) hu
  exact (intervalIntegral.integral_hasDerivAt_right (ha.continuous.intervalIntegrable _ _)
    ha.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter ha.continuous.continuousAt
    ).congr_of_eventuallyEq he

end GPAM
