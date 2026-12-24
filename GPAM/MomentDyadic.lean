module

public import GPAM.MomentCancellation

/-! # Smooth annular pieces of the singular kernel -/

@[expose] public section
noncomputable section

open MeasureTheory Filter Real Set Topology
open scoped ContDiff

namespace GPAM.Moment

variable {χ : Plane → ℝ}

def scale (j : ℕ) (p : Plane) : Plane := (4^j * p.1,2^j * p.2)

def piece (χ : Plane → ℝ) (j : ℕ) (p : Plane) :=
  localKernel (χ ∘ scale j) p - localKernel (χ ∘ scale (j+1)) p

@[simp] theorem scale_zero : scale 0 = id := by
  ext <;> simp [scale]

theorem scale_succ (j : ℕ) : scale (j+1) = scale j ∘ dilate := by
  ext p <;> simp [scale,dilate,pow_succ,mul_assoc]

theorem scale_comm (j : ℕ) : scale (j+1) = dilate ∘ scale j := by
  ext p <;> simp [scale,dilate,pow_succ',mul_assoc]

theorem Cutoff.scaled (h : Cutoff χ) (j : ℕ) : Cutoff (χ ∘ scale j) := by
  induction j with
  | zero => simpa only [scale_zero,Function.comp_id] using h
  | succ j ih => rw [scale_succ,← Function.comp_assoc]; exact ih.dilate

theorem Cutoff.piece_smooth (h : Cutoff χ) (j : ℕ) : ContDiff ℝ ∞ (piece χ j) := by
  have he : piece χ j = remainder (χ ∘ scale (j+1)) - remainder (χ ∘ scale j) := by
    funext p
    simp [remainder,piece]
  rw [he]
  exact (h.scaled (j+1)).smooth_remainder.sub (h.scaled j).smooth_remainder

theorem Cutoff.piece_compact (h : Cutoff χ) (j : ℕ) : HasCompactSupport (piece χ j) :=
  (h.scaled j).compact.sub (h.scaled (j+1)).compact

theorem Cutoff.piece_near (h : Cutoff χ) (j : ℕ) : piece χ j =ᶠ[𝓝 0] 0 := by
  filter_upwards [(h.scaled j).near,(h.scaled (j+1)).near] with p ha hb
  simp only [piece,localKernel,ha,hb,sub_self,Pi.zero_apply]

theorem Cutoff.piece_support (h : Cutoff χ) (j : ℕ) {p : Plane} (hp : piece χ j p ≠ 0) :
    0 < p.1 ∧ √|p.1| + |p.2| ≤ (2:ℝ)⁻¹^j := by
  have ht : 0 < p.1 := by
    by_contra! hle
    exact hp (by simp [piece,localKernel,heat_zero hle])
  have hs : scale j p ∈ box := by
    by_contra hb
    have hu : χ (scale j p) = 0 := Function.notMem_support.mp (fun h' => hb (h.support h'))
    have hv : χ (scale (j+1) p) = 0 := by
      rw [scale_comm]
      exact Function.notMem_support.mp (fun h' => hb (h.dilate.support h'))
    exact hp (by simp [piece,localKernel,hu,hv])
  have hx : (2:ℝ)^j * |p.2| ≤ 1/4 := by
    rw [← abs_of_pos (by positivity : 0 < (2:ℝ)^j),←abs_mul]
    exact abs_le.mpr ⟨by simpa only [neg_div,scale] using hs.2.1,hs.2.2⟩
  have hh : (2:ℝ)^j * √|p.1| ≤ 1/4 := by
    have he : ((2:ℝ)^j * √|p.1|)^2 ≤ 1/16 := by
      rw [mul_pow,sq_sqrt (abs_nonneg _),abs_of_pos ht,←pow_mul,mul_comm j, pow_mul]
      norm_num
      exact hs.1.2
    nlinarith
  refine ⟨ht,?_⟩
  rw [inv_pow, ← one_div,le_div_iff₀ (by positivity),mul_comm,mul_add]
  linarith

theorem heat_scale (j : ℕ) (p : Plane) :
    (2:ℝ)^j * heat (scale j p).1 (scale j p).2 = heat p.1 p.2 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [scale_comm,pow_succ,mul_assoc,Function.comp_apply,dilate,heat_dilation]
    exact ih

theorem piece_scale (χ : Plane → ℝ) (j : ℕ) (p : Plane) :
    piece χ j p = (2:ℝ)^j * piece χ 0 (scale j p) := by
  simp only [piece,localKernel,Function.comp_apply,scale_zero,id_eq,mul_sub]
  rw [mul_left_comm,mul_left_comm ((2:ℝ)^j),heat_scale]
  rw [scale_comm j,scale_comm 0,scale_zero]
  rfl

theorem Cutoff.piece_moment (h : Cutoff χ) {m n : ℕ} (hm : moment χ m n = 0) (j : ℕ) :
    (∫ p : Plane, p.1^m * p.2^n * piece χ j p) = 0 := by
  have hz (k : ℕ) : moment (χ ∘ scale k) m n = 0 := by
    induction k with
    | zero => simpa only [scale_zero,Function.comp_id] using hm
    | succ k ih =>
      rw [scale_succ,←Function.comp_assoc]
      exact (mul_eq_zero.mp (((h.scaled k).moment_dilate m n).trans ih)).resolve_left
        (zero_lt_one.trans (massFactor_gt _)).ne'
  simp only [piece,mul_sub]
  change (∫ p : Plane, weighted (χ ∘ scale j) m n p - weighted (χ ∘ scale (j+1)) m n p) = 0
  rw [integral_sub ((h.scaled j).integrable m n) ((h.scaled (j+1)).integrable m n)]
  exact sub_eq_zero.mpr ((hz j).trans (hz (j+1)).symm)

theorem Cutoff.sum_pieces (h : Cutoff χ) (p : Plane) :
    HasSum (fun j => piece χ j p) (localKernel χ p) := by
  have he : ∀ᶠ j in atTop, localKernel (χ ∘ scale j) p = 0 := by
    by_cases ht : 0 < p.1
    · have hlim := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 4)).atTop_mul_const ht
      filter_upwards [hlim.eventually (eventually_gt_atTop (1/16))] with j hj
      have hz : χ (scale j p) = 0 :=
        Function.notMem_support.mp fun ha => hj.not_ge (h.support ha).1.2
      simp [localKernel,hz]
    exact Eventually.of_forall fun j => by simp [localKernel,heat_zero (not_lt.mp ht)]
  obtain ⟨N,hN⟩ := eventually_atTop.1 he
  have hs : (∑ j ∈ Finset.range N, piece χ j p) = localKernel χ p := by
    rw [show (∑ j ∈ Finset.range N, piece χ j p) = _ from
      Finset.sum_range_sub' (fun j => localKernel (χ ∘ scale j) p) N, hN N le_rfl]
    simp
  rw [← hs]
  apply hasSum_sum_of_ne_finset_zero
  intro j hj
  have hj' := Nat.le_of_not_gt (fun hl => hj (Finset.mem_range.mpr hl))
  rw [piece,hN j hj',hN (j+1) (by omega),sub_zero]

end GPAM.Moment
