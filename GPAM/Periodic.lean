module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Periodisation of the spatial bumps in §2.1, including separation under doubling. -/

@[expose] public section

noncomputable section
namespace GPAM

open Real Set Filter Topology MeasureTheory
open scoped ContDiff

/-- The open arc used for the spatial construction, expressed on the cover. -/
def arc : Set ℝ := Ioo (3 * π / 4) (5 * π / 4)

/-- Extend a function on the fundamental interval by periodicity. -/
def per (f : ℝ → ℝ) (x : ℝ) : ℝ := f (toIcoMod two_pi_pos 0 x)

theorem per_periodic (f : ℝ → ℝ) : Function.Periodic (per f) (2 * π) :=
  (toIcoMod_periodic two_pi_pos 0).comp f

theorem zero_off_arc {f : ℝ → ℝ} (hf : tsupport f ⊆ arc)
    {x : ℝ} (hx : x ∉ arc) : f x = 0 := by
  by_contra hn
  exact hx (hf (subset_tsupport f hn))

theorem per_eq_on {f : ℝ → ℝ} (hf : tsupport f ⊆ arc)
    {x : ℝ} (hl : -(π / 2) < x) (hu : x < 2 * π) : per f x = f x := by
  have hp := Real.pi_pos
  by_cases hx : 0 ≤ x
  · rw [per, (toIcoMod_eq_self two_pi_pos).mpr ⟨hx, by linarith⟩]
  have h : per f x = per f (x + 2 * π) := ((per_periodic f) x).symm
  rw [h, per, (toIcoMod_eq_self two_pi_pos).mpr ⟨by linarith, by linarith⟩]
  rw [zero_off_arc hf (x := x + 2 * π) (by intro h; unfold arc at h; linarith [h.2]),
    zero_off_arc hf (x := x) (by intro h; unfold arc at h; linarith [h.1])]

theorem per_eqOn {f : ℝ → ℝ} (hf : tsupport f ⊆ arc) :
    EqOn (per f) f (uIcc 0 (2 * π)) := by
  rw [uIcc_of_le two_pi_pos.le]
  intro x hx
  rcases hx.2.eq_or_lt with h | h
  · rw [h, ← zero_add (2 * π), per_periodic f]
    have hp := Real.pi_pos
    rw [zero_add, per_eq_on hf (by linarith) two_pi_pos,
      zero_off_arc hf (x := 0) (by intro h; unfold arc at h; linarith [h.1]),
      zero_off_arc hf (x := 2 * π) (by intro h; unfold arc at h; linarith [h.2])]
  exact per_eq_on hf (by linarith [hx.1, Real.pi_pos]) h

theorem per_local {f : ℝ → ℝ} (hf : tsupport f ⊆ arc) (x : ℝ) :
    per f =ᶠ[𝓝 x] fun y => f (y - toIcoDiv two_pi_pos 0 x • (2 * π)) := by
  let k := toIcoDiv two_pi_pos 0 x
  have hx : x - k • (2 * π) ∈ Ico 0 (0 + 2 * π) := toIcoMod_mem_Ico two_pi_pos 0 x
  have h : ContinuousAt (fun y : ℝ => y - k • (2 * π)) x := by fun_prop
  have hm : x - k • (2 * π) ∈ Ioo (-(π / 2)) (2 * π) :=
    ⟨by linarith [hx.1, Real.pi_pos], by linarith [hx.2]⟩
  filter_upwards [h.eventually (isOpen_Ioo.mem_nhds hm)] with y hy
  convert per_eq_on hf hy.1 hy.2 using 1
  simp only [per, toIcoMod_sub_zsmul]

theorem per_smooth {f : ℝ → ℝ} (hf : tsupport f ⊆ arc) (hs : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (per f) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  apply ContDiffAt.congr_of_eventuallyEq _ (per_local hf x)
  exact (hs.comp (contDiff_id.sub contDiff_const)).contDiffAt

theorem per_double_zero {f g : ℝ → ℝ} (hf : tsupport f ⊆ arc) (hg : tsupport g ⊆ arc)
    (x : ℝ) : per f x * per g (2 * x) = 0 := by
  apply mul_eq_zero.mpr
  by_cases h : per f x = 0
  · exact Or.inl h
  right
  let y := toIcoMod two_pi_pos 0 x
  have hy : 3 * π / 4 < y ∧ y < 5 * π / 4 := hf (subset_tsupport f h)
  have he : per g (2 * x) = per g (2 * y) := by
    have e : 2 * x = 2 * y + (2 * toIcoDiv two_pi_pos 0 x) • (2 * π) := by
      rw [two_mul (toIcoDiv _ _ _), add_smul, two_mul x, two_mul y, add_add_add_comm,
        show y + toIcoDiv two_pi_pos 0 x • (2 * π) = x from
          toIcoMod_add_toIcoDiv_zsmul two_pi_pos 0 x]
    rw [e, per, toIcoMod_add_zsmul]
    rfl
  rw [he]
  have hp := Real.pi_pos
  rcases lt_or_ge (2 * y) (2 * π) with hh | hh
  · rw [per_eq_on hg (by linarith) hh]
    apply zero_off_arc hg
    intro hm
    unfold arc at hm
    linarith [hm.2]
  rw [← (per_periodic g).sub_eq (2 * y), per_eq_on hg (by linarith) (by linarith)]
  apply zero_off_arc hg
  intro hm
  unfold arc at hm
  linarith [hm.1]

theorem integral_frequency (f : ℝ → ℝ) (hf : Continuous f)
    (hp : Function.Periodic f (2 * π)) (n : ℕ) (hn : 0 < n) :
    (∫ x in (0 : ℝ)..2 * π, f (n * x)) = ∫ x in (0 : ℝ)..2 * π, f x := by
  have hi := hp.intervalIntegral_add_zsmul_eq (n : ℤ) 0 (fun _ _ => hf.intervalIntegrable _ _)
  simp only [zero_add, zsmul_eq_mul, Int.cast_natCast] at hi
  rw [intervalIntegral.integral_comp_mul_left f (by positivity : (n : ℝ) ≠ 0),
    mul_zero, hi, smul_eq_mul, inv_mul_cancel_left₀ (by positivity : (n : ℝ) ≠ 0)]

end GPAM
