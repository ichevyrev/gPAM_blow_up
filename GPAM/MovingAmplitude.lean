module

public import GPAM.EntireKernel
public import GPAM.WaveLocal
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Moving amplitudes in Lemma 4.2

Once the dilated cutoff covers the time support of C, only the constant
part of the square root is affected by the cutoff. This gives bounds
for every mixed derivative with a constant independent of the frequency.
-/

@[expose] public section
noncomputable section

open Real Set
open scoped ContDiff
namespace GPAM.Six.Osc
open Negative

variable {C : Field} {κ : ℝ}

def movingAmplitude (χ : ℝ → ℝ) (C : Field) (κ : ℝ) (n : ℕ) (t x : ℝ) :=
  χ (t/(n:ℝ)) * √(2 * (κ - C t x))

private theorem scaled_mixed {A : ℕ → Field} {B : Field} {g : ℝ → ℝ} {R : ℝ}
    (hB : BandKernel B) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (he : ∀ n : ℕ, R ≤ (n:ℝ) → ∀ t x, A n t x = B t x + g (t/n))
    (q : List Axis) :
    ∃ d : ℝ → ℝ, ContDiff ℝ ∞ d ∧ HasCompactSupport d ∧
      ∀ n : ℕ, R ≤ (n:ℝ) → ∀ t x,
        mixed q (A n) t x = mixed q B t x + (n:ℝ)⁻¹ ^ q.length * d (t/n) := by
  induction q with
  | nil =>
    exact ⟨g,hg,hc,fun n hn t x => by
      simpa only [mixed,List.length_nil,pow_zero,one_mul] using he n hn t x⟩
  | cons i q ih =>
    obtain ⟨d,hd,hcd,h⟩ := ih
    have hu := band_mixed hB q
    cases i with
    | time =>
      refine ⟨deriv d, (contDiff_infty_iff_deriv.mp hd).2, hcd.deriv, fun n hn t x => ?_⟩
      have hh := ((hd.differentiable (by simp) (t/n)).hasDerivAt.comp t
        ((hasDerivAt_id' t).div_const (n:ℝ))).const_mul ((n:ℝ)⁻¹ ^ q.length)
      have ht := ((hu.time x).differentiable (by simp) t).hasDerivAt.add hh
      simp only [mixed,kernelDt,h n hn,List.length_cons]
      rw [show (fun s => mixed q B s x + (n:ℝ)⁻¹ ^ q.length * d (s/n)) =
          ((fun s => mixed q B s x) + fun s => (n:ℝ)⁻¹ ^ q.length * (d ∘ fun r => r/n) s)
        from rfl, ht.deriv, pow_succ]
      ring
    | space =>
      refine ⟨fun _ => 0,contDiff_const, HasCompactSupport.zero, fun n hn t x => ?_⟩
      have heq : mixed q (A n) t =
          fun y => mixed q B t y + (n:ℝ)⁻¹ ^ q.length * d (t/n) := funext (h n hn t)
      simp only [mixed,kernelDx,heq,mul_zero,add_zero]
      exact (((hu.space t).differentiable (by simp) x).hasDerivAt.add_const _).deriv

private theorem uniform_mixed {A : ℕ → Field} {B : Field} {g : ℝ → ℝ} {R : ℝ}
    (hA : ∀ n : ℕ, 1 ≤ (n:ℝ) → BandKernel (A n))
    (hB : BandKernel B) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (he : ∀ n : ℕ, R ≤ (n:ℝ) → ∀ t x, A n t x = B t x + g (t/n))
    (q : List Axis) :
    ∃ M : ℝ, 0 < M ∧ ∀ n : ℕ, 1 ≤ (n:ℝ) → ∀ t x, |mixed q (A n) t x| ≤ M := by
  obtain ⟨d,hd,hcd,hdq⟩ := scaled_mixed hB hg hc he q
  obtain ⟨D,hD⟩ := hcd.exists_bound_of_continuous hd.continuous
  obtain ⟨E,hE,hq⟩ := (band_mixed hB q).bounded
  choose F hF hf using fun n : ℕ =>
    (band_mixed (hA (n+1) (by simp)) q).bounded
  let S := Finset.range ⌈R⌉₊
  let L := ∑ i ∈ S, F i
  have hL : 0 ≤ L := Finset.sum_nonneg fun i _ => (hF i).le
  refine ⟨max (E+|D|) L, by positivity, fun n hn t x => ?_⟩
  rcases le_or_gt R (n:ℝ) with hr|hr
  · rw [hdq n hr t x]
    refine (abs_add_le ..).trans ((add_le_add (hq t x) ?_).trans (le_max_left ..))
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)⁻¹ ^ q.length)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (by positivity)
      (inv_le_one_of_one_le₀ hn))).trans ((hD _).trans (le_abs_self _))
  cases n with
  | zero => norm_num at hn
  | succ n =>
    have hmem : n ∈ S := Finset.mem_range.mpr
      (lt_trans (Nat.lt_succ_self n) (Nat.lt_ceil.mpr hr))
    exact (hf n t x).trans ((Finset.single_le_sum (f := F)
      (fun i _ => (hF i).le) hmem).trans (le_max_right ..))

/-- The single cutoff and the precise sequence of amplitudes of Lemma 4.2.
Each mixed derivative has its own global bound uniform over n ≥ 1. -/
theorem moving_amplitude (hC : BandKernel C) (hκ : ∀ t x, C t x < κ) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      (∀ t, |t| ≤ 1 → χ t = 1) ∧
      (∀ n : ℕ, 1 ≤ (n:ℝ) → BandKernel (movingAmplitude χ C κ n) ∧
        (∀ t, 2*(n:ℝ) < |t| → movingAmplitude χ C κ n t = 0) ∧
        ∀ t, |t| ≤ (n:ℝ) → ∀ x, (movingAmplitude χ C κ n t x)^2/2 = κ - C t x) ∧
      ∀ q : List Axis, ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, 1 ≤ (n:ℝ) → ∀ t x,
        |mixed q (movingAmplitude χ C κ n) t x| ≤ B := by
  let χ : ContDiffBump (0 : ℝ) := ⟨1,2,zero_lt_one,one_lt_two⟩
  let D (t x : ℝ) := √(2 * (κ - C t x))
  have hs : ContDiff ℝ ∞ D.uncurry := by
    have hg : ContDiff ℝ ∞ (fun z : Point => 2 * (κ - C z.1 z.2)) :=
      contDiff_const.mul (contDiff_const.sub hC.smooth)
    exact hg.sqrt (fun z => (mul_pos zero_lt_two (sub_pos.mpr (hκ z.1 z.2))).ne')
  have ho (t : ℝ) (ht : |t| ≤ 1) : χ t = 1 :=
    χ.one_of_mem_closedBall (by rw [Metric.mem_closedBall,dist_zero_right,norm_eq_abs]; exact ht)
  have he (n : ℕ) (hn : 1 ≤ (n:ℝ)) (t : ℝ) (ht : |t| ≤ (n:ℝ)) : χ (t/n) = 1 := by
    apply ho
    rw [abs_div,abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n),div_le_iff₀ (zero_lt_one.trans_le hn),one_mul]
    exact ht
  have hz (n : ℕ) (hn : 1 ≤ (n:ℝ)) (t : ℝ) (ht : 2*(n:ℝ) < |t|) :
      movingAmplitude χ C κ n t = 0 := by
    have hχ : χ (t/n) = 0 := χ.zero_of_le_dist (by
      rw [dist_zero_right,norm_eq_abs,abs_div,abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n),
        le_div_iff₀ (zero_lt_one.trans_le hn)]
      exact ht.le)
    funext x
    simp [movingAmplitude,hχ]
  have hA (n : ℕ) (hn : 1 ≤ (n:ℝ)) : BandKernel (movingAmplitude χ C κ n) :=
    ⟨(χ.contDiff.comp (contDiff_fst.div_const (n:ℝ))).mul hs,
      fun t x => by simp only [movingAmplitude,hC.periodic t x], 2*n, hz n hn⟩
  refine ⟨χ,χ.contDiff,χ.hasCompactSupport,ho,fun n hn => ⟨hA n hn,hz n hn,?_⟩,?_⟩
  · intro t ht x
    rw [movingAmplitude,he n hn t ht,one_mul,sq_sqrt (mul_pos zero_lt_two (sub_pos.mpr (hκ t x))).le]
    ring
  obtain ⟨R,hR⟩ := hC.band
  let c := √(2*κ)
  let B (t x : ℝ) := D t x - c
  have hB : BandKernel B := by
    refine ⟨hs.sub contDiff_const, fun t x => by simp only [B,D,hC.periodic t x],
      R, fun t ht => ?_⟩
    funext x
    simp [B,D,c,hR t ht]
  refine uniform_mixed (R := max 1 R) (g := fun s => χ s * c) hA hB
    (χ.contDiff.mul contDiff_const) χ.hasCompactSupport.mul_right ?_
  intro n hn t x
  rcases le_or_gt |t| R with ht|ht
  · simp [movingAmplitude,B,D,he n (max_le_iff.mp hn).1 t (ht.trans (max_le_iff.mp hn).2)]
  simp [movingAmplitude,B,D,c,hR t ht]

end GPAM.Six.Osc
