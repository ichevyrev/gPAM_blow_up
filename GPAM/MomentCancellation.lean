module

public import GPAM.MomentCutoff

/-!
# Moment-cancelling decomposition on the plane

Under contraction by one dyadic parabolic scale, a heat kernel moment
of degree j is divided by 2^(j+2). A normalized difference kills that
degree, keeps the singularity unchanged, and preserves every earlier
zero. Iteration works for any prescribed finite cancellation order.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Real Set Topology
open scoped ContDiff

namespace GPAM.Moment

variable {χ : Plane → ℝ}

def dilate (p : Plane) : Plane := (4*p.1,2*p.2)

def massFactor (j : ℕ) := (2:ℝ)^(j+2)

def cancel (j : ℕ) (χ : Plane → ℝ) (p : Plane) :=
  (massFactor j * χ (dilate p) - χ p) / (massFactor j - 1)

theorem massFactor_gt (j : ℕ) : 1 < massFactor j :=
  one_lt_pow₀ (by norm_num) (by omega)

theorem Cutoff.dilate (h : Cutoff χ) : Cutoff (χ ∘ Moment.dilate) := by
  have hc : ContDiff ℝ ∞ Moment.dilate := by unfold Moment.dilate; fun_prop
  refine ⟨h.smooth.comp hc,h.near.comp_tendsto ?_,?_⟩
  · have hh := hc.continuous.tendsto 0
    rwa [show Moment.dilate 0 = 0 by simp [Moment.dilate]] at hh
  intro p hp
  have hh := h.support (show Moment.dilate p ∈ Function.support χ from hp)
  obtain ⟨⟨a,b⟩,⟨c,d⟩⟩ := hh
  simp only [box,mem_prod,mem_Icc]
  simp only [Moment.dilate] at a b c d
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

theorem Cutoff.cancel (h : Cutoff χ) (j : ℕ) : Cutoff (Moment.cancel j χ) := by
  refine ⟨((contDiff_const.mul h.dilate.smooth).sub h.smooth).div_const _,?_,?_⟩
  · filter_upwards [h.dilate.near,h.near] with p ha hb
    change χ (Moment.dilate p) = 1 at ha
    change χ p = 1 at hb
    simp [Moment.cancel,ha,hb,sub_ne_zero.mpr (massFactor_gt j).ne']
  intro p hp
  by_contra ht
  have hh (ψ : Plane → ℝ) (hv : Cutoff ψ) : ψ p = 0 :=
    Function.notMem_support.mp (fun he => ht (hv.support he))
  have he : χ (Moment.dilate p) = 0 := hh _ h.dilate
  exact hp (by simp [Moment.cancel,he,hh _ h])

private theorem weighted_dilate (χ : Plane → ℝ) (m n : ℕ) (p : Plane) :
    massFactor (2*m+n) * weighted (χ ∘ dilate) m n p =
      8 * weighted χ m n (dilate p) := by
  simp only [weighted,localKernel,Function.comp_apply,dilate]
  rw [← heat_dilation p.1 p.2,massFactor,pow_add,pow_add,pow_mul,mul_pow,mul_pow]
  norm_num
  ring

theorem Cutoff.moment_dilate (h : Cutoff χ) (m n : ℕ) :
    massFactor (2*m+n) * moment (χ ∘ Moment.dilate) m n = moment χ m n := by
  have h₁ := h.dilate.integrable m n
  have h₂ := h.integrable m n
  rw [Measure.volume_eq_prod] at h₁ h₂
  rw [moment,moment,Measure.volume_eq_prod,integral_prod _ h₁,integral_prod _ h₂,← integral_const_mul]
  have step (t : ℝ) : massFactor (2*m+n) *
      (∫ x, weighted (χ ∘ Moment.dilate) m n (t,x)) =
      4 * (∫ x, weighted χ m n (4*t,x)) := by
    rw [← integral_const_mul]
    simp only [weighted_dilate,Moment.dilate,integral_const_mul]
    rw [Measure.integral_comp_mul_left (fun y => weighted χ m n (4*t,y)) 2]
    norm_num
    ring
  simp_rw [step]
  rw [integral_const_mul,Measure.integral_comp_mul_left
    (fun s => ∫ y, weighted χ m n (s,y)) 4]
  norm_num
  ring

theorem Cutoff.moment_cancel (h : Cutoff χ) (j m n : ℕ) :
    moment (Moment.cancel j χ) m n =
      (massFactor j * moment (χ ∘ Moment.dilate) m n - moment χ m n) / (massFactor j - 1) := by
  rw [moment,moment,moment,← integral_const_mul,
    ← integral_sub ((h.dilate.integrable m n).const_mul _) (h.integrable m n),← integral_div]
  congr 1
  funext p
  simp only [weighted,localKernel,Moment.cancel,Function.comp_apply]
  ring

/-- Smooth signed cutoffs cancelling all moments through an arbitrary degree. -/
theorem exists_cutoff (N : ℕ) :
    ∃ χ : Plane → ℝ, Cutoff χ ∧ ∀ m n, 2*m+n < N → moment χ m n = 0 := by
  induction N with
  | zero =>
    obtain ⟨χ,h⟩ := cutoff_exists
    exact ⟨χ,h,fun _ _ hn => False.elim (by omega)⟩
  | succ N ih =>
    obtain ⟨χ,h,hm⟩ := ih
    refine ⟨cancel N χ,h.cancel N,fun m n hn => ?_⟩
    rw [h.moment_cancel]
    rcases (Nat.lt_succ_iff.mp hn).eq_or_lt with he | he
    · rw [← he,h.moment_dilate,sub_self,zero_div]
    have hz : moment (χ ∘ dilate) m n = 0 :=
      (mul_eq_zero.mp ((h.moment_dilate m n).trans (hm m n he))).resolve_left
        (zero_lt_one.trans (massFactor_gt _)).ne'
    rw [hz,hm m n he,mul_zero,sub_zero,zero_div]

end GPAM.Moment
