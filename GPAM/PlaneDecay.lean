module

public import GPAM.MomentCutoff
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Decay of the smooth plane remainder

Outside the cutoff, parabolic rescaling brings the point to a compact
set without reaching the support of the cutoff. The kernel contributes
one inverse power of the scale. Each Fréchet derivative contributes
at least one more. For order zero on bounded time strips we use
causality and the estimate for one derivative.
-/

public section
noncomputable section

open Set Real Filter Topology
open scoped ContDiff
namespace GPAM.Moment

variable {χ : Plane → ℝ} {r : ℝ}

private def shrink (r : ℝ) : Plane →L[ℝ] Plane :=
  ((r^2)⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    (r⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ)

private theorem shrink_apply (r : ℝ) (p : Plane) :
    shrink r p = (p.1/r^2,p.2/r) := by
  simp [shrink,div_eq_inv_mul]

private theorem shrink_norm (hr : 1 ≤ r) : ‖shrink r‖ ≤ r⁻¹ := by
  have hp := zero_lt_one.trans_le hr
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro p
  rw [shrink_apply,Prod.norm_def,Prod.norm_def]
  simp only [norm_eq_abs,abs_div,abs_of_pos hp,abs_of_pos (sq_pos_of_pos hp)]
  rw [← div_eq_inv_mul]
  exact max_le
    ((div_le_div_of_nonneg_right (le_max_left ..) (sq_nonneg _)).trans
      (div_le_div_of_nonneg_left (by positivity) hp (le_self_pow₀ hr (by decide))))
    (div_le_div_of_nonneg_right (le_max_right ..) hp.le)

private theorem scale_heat (hr : 0 < r) (p : Plane) :
    heat p.1 p.2 = r⁻¹ * heat (shrink r p).1 (shrink r p).2 := by
  rw [shrink_apply]
  by_cases ht : 0 < p.1
  · rw [heat,ite_eq_left ht,heat,ite_eq_left (div_pos ht (sq_pos_of_pos hr)),
      sqrt_div ht.le,sqrt_sq hr.le,
      show p.2 / r / (2 * (√p.1 / r)) = p.2 / (2 * √p.1) by field_simp]
    field_simp
  rw [heat_zero (not_lt.mp ht),heat_zero
    (div_nonpos_of_nonpos_of_nonneg (not_lt.mp ht) (sq_nonneg r)),mul_zero]

/-- At scale one the identity holds everywhere. At larger scales the
two points are outside the compact cutoff, also in a neighbourhood. -/
private theorem Cutoff.scale_near (h : Cutoff χ) (p : Plane)
    (hr : r = max 1 (max √|p.1| |p.2|)) :
    remainder χ =ᶠ[𝓝 p] r⁻¹ • (remainder χ ∘ shrink r) := by
  have hr' : 1 ≤ r := hr.symm ▸ le_max_left ..
  rcases hr'.eq_or_lt with he | he
  · subst r
    filter_upwards with q
    simp [← he,shrink_apply]
  have hp := zero_lt_one.trans he
  have ha : r = √|p.1| ∨ r = |p.2| := by
    have hu : 1 < max √|p.1| |p.2| := by
      by_contra! hle
      rw [hr,max_eq_left hle] at he
      exact lt_irrefl _ he
    rw [hr,max_eq_right hu.le]
    exact max_choice _ _
  have outside {z : Plane} (hz : z ∈ box) : |z.1| ≤ 1/16 ∧ |z.2| ≤ 1/4 :=
    ⟨abs_le.mpr ⟨by linarith [hz.1.1],hz.1.2⟩,
      abs_le.mpr ⟨by linarith [hz.2.1],hz.2.2⟩⟩
  have h₁ : p ∉ box := by
    intro hz
    obtain ⟨ht,hx⟩ := outside hz
    rcases ha with h₁|h₁
    · nlinarith [show r^2 = |p.1| by rw [h₁,sq_sqrt (abs_nonneg _)]]
    · linarith
  have h₂ : shrink r p ∉ box := by
    intro hz
    obtain ⟨ht,hx⟩ := outside hz
    rw [shrink_apply,abs_div,abs_of_pos (sq_pos_of_pos hp),div_le_iff₀ (sq_pos_of_pos hp)] at ht
    rw [shrink_apply,abs_div,abs_of_pos hp,div_le_iff₀ hp] at hx
    rcases ha with h₂|h₂
    · nlinarith [show r^2 = |p.1| by rw [h₂,sq_sqrt (abs_nonneg _)]]
    · linarith
  have ho := compact_box.isClosed.isOpen_compl
  filter_upwards [ho.mem_nhds h₁, (shrink r).continuous.continuousAt.eventually
    (ho.mem_nhds h₂)] with q hq hq'
  have hz : χ q = 0 := Function.notMem_support.mp fun ha => hq (h.support ha)
  have hz' : χ (shrink r q) = 0 := Function.notMem_support.mp fun ha => hq' (h.support ha)
  simpa only [remainder,localKernel,hz,hz',zero_mul,sub_zero,Pi.smul_apply,Function.comp_apply,
    smul_eq_mul] using scale_heat hp q

/-- Uniform parabolic decay of all Fréchet derivatives. -/
theorem Cutoff.parabolic_decay (h : Cutoff χ) (n : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ t x : ℝ, let r := max 1 (max √|t| |x|)
      ‖iteratedFDeriv ℝ n (remainder χ) (t,x)‖ ≤ B * r⁻¹ ^ (n+1) := by
  have hc : Continuous (iteratedFDeriv ℝ n (remainder χ)) :=
    h.smooth_remainder.continuous_iteratedFDeriv (by simp)
  have hk : IsCompact (Icc (-1:ℝ) 1 ×ˢ Icc (-1:ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max 1 B, lt_max_of_lt_left zero_lt_one, ?_⟩
  intro t x r
  have hr : 1 ≤ r := le_max_left ..
  have hp := zero_lt_one.trans_le hr
  have ht : |t| ≤ r^2 := (sqrt_le_iff.mp
    (show √|t| ≤ r from (le_max_left ..).trans (le_max_right ..))).2
  have hx : |x| ≤ r := (le_max_right ..).trans (le_max_right ..)
  have hq : shrink r (t,x) ∈ Icc (-1:ℝ) 1 ×ˢ Icc (-1:ℝ) 1 := by
    rw [shrink_apply]
    exact ⟨abs_le.mp (by rw [abs_div,abs_of_pos (sq_pos_of_pos hp),
      div_le_iff₀ (sq_pos_of_pos hp),one_mul]; exact ht),
      abs_le.mp (by rw [abs_div,abs_of_pos hp,div_le_iff₀ hp,one_mul]; exact hx)⟩
  have hs : ContDiff ℝ n (remainder χ ∘ shrink r) :=
    (h.smooth_remainder.comp (shrink r).contDiff).of_le (by simp)
  have he := h.scale_near (t,x) (r := r) rfl
  rw [(he.iteratedFDeriv (𝕜 := ℝ) n).eq_of_nhds,
    iteratedFDeriv_const_smul_apply hs.contDiffAt,norm_smul,
    norm_eq_abs,abs_of_pos (inv_pos.mpr hp),
    (shrink r).iteratedFDeriv_comp_right h.smooth_remainder _ (by simp)]
  have hh := (iteratedFDeriv ℝ n (remainder χ) (shrink r (t,x))).norm_compContinuousLinearMap_le
    (fun _ => shrink r)
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hh
  rw [pow_succ,← mul_assoc,mul_comm _ r⁻¹]
  refine mul_le_mul_of_nonneg_left (hh.trans ?_) (by positivity)
  exact mul_le_mul ((hB _ hq).trans (le_max_right ..))
    (pow_le_pow_left₀ (norm_nonneg _) (shrink_norm hr) n) (by positivity)
    (zero_le_one.trans (le_max_left ..))

theorem Cutoff.derivative_decay (h : Cutoff χ) (n : ℕ) (hn : n ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ t x : ℝ,
      ‖iteratedFDeriv ℝ n (remainder χ) (t,x)‖ ≤ C / (1 + x^2) := by
  obtain ⟨B,hB,hb⟩ := h.parabolic_decay n
  refine ⟨2*B,by positivity,fun t x => (hb t x).trans ?_⟩
  let r := max 1 (max √|t| |x|)
  have hr : 1 ≤ r := le_max_left ..
  have hp := zero_lt_one.trans_le hr
  have hx : |x| ≤ r := (le_max_right ..).trans (le_max_right ..)
  have hs : x^2 ≤ r^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hx _
  have ht : 1+x^2 ≤ 2*r^2 := by nlinarith
  change B * r⁻¹ ^ (n+1) ≤ _
  rw [pow_succ]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right
      (pow_le_of_le_one (by positivity) (inv_le_one_of_one_le₀ hr) hn) (by positivity)) hB.le).trans ?_
  rw [← sq,inv_pow, ← div_eq_mul_inv]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left ht hB.le]

/-- For the value itself we use the first derivative estimate along
the vertical segment starting at time zero. -/
theorem Cutoff.value_decay (h : Cutoff χ) :
    ∃ B : ℝ, 0 < B ∧ ∀ t x : ℝ, ‖remainder χ (t,x)‖ ≤ B * |t| / (1 + x^2) := by
  obtain ⟨B,hB,hb⟩ := h.derivative_decay 1 one_ne_zero
  refine ⟨B,hB,fun t x => ?_⟩
  let f (s : ℝ) := remainder χ (s,x)
  let df (s : ℝ) := fderiv ℝ (remainder χ) (s,x) (1,0)
  have hd (s : ℝ) : HasDerivAt f (df s) s :=
    (h.smooth_remainder.differentiable (by simp) (s,x)).hasFDerivAt.comp_hasDerivAt (f := fun s => (s,x)) s
      ((hasDerivAt_id' s).prodMk (hasDerivAt_const _ x))
  have hl (s : ℝ) : ‖df s‖ ≤ B / (1 + x^2) := by
    have hu := hb s x
    rw [norm_iteratedFDeriv_one] at hu
    simpa [df, Prod.norm_def] using
      (fderiv ℝ (remainder χ) (s,x)).le_of_opNorm_le hu (1,0)
  have hle := (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ => (hd s).hasDerivWithinAt) (fun s _ => hl s)
    (mem_univ (0:ℝ)) (mem_univ t)
  simpa only [f,(causal χ le_rfl x).2,sub_zero,norm_eq_abs,div_mul_eq_mul_div] using hle

theorem Cutoff.decay_on (h : Cutoff χ) (R : ℝ) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t x : ℝ, |t| ≤ R →
      ‖iteratedFDeriv ℝ n (remainder χ) (t,x)‖ ≤ C / (1 + x^2) := by
  by_cases hn : n = 0
  · subst n
    obtain ⟨B,hB,hb⟩ := h.value_decay
    refine ⟨B*(|R|+1),by positivity,fun t x ht => ?_⟩
    rw [norm_iteratedFDeriv_zero]
    exact (hb t x).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (ht.trans ((le_abs_self _).trans (lt_add_one _).le)) hB.le)
      (by positivity))
  obtain ⟨C,hC,hc⟩ := h.derivative_decay n hn
  exact ⟨C,hC,fun t x _ => hc t x⟩

end GPAM.Moment
