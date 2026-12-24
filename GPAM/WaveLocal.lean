module

public import GPAM.WaveProducts
public import GPAM.WaveLift
public import GPAM.LocalTopology
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! # Localisation in time and the constant counterterm

We fix the compact strip first, including the unit margin for tests.
Its amplitude stays fixed while the spatial frequency tends to infinity.
This order avoids estimates on derivatives of moving time cutoffs.
-/

@[expose] public section
noncomputable section

open Real Filter Set
open scoped ContDiff
namespace GPAM.Six.Osc
open Negative

variable {ξ C Q A b v r K : Field} {d : Data} {κ R β ε T : ℝ}

/-- The square supplies κ − C throughout every relevant test support. -/
theorem amplitude (hC : BandKernel C) (hκ : ∀ t x, C t x < κ) (R : ℝ) :
    ∃ A : Field, BandKernel A ∧ (∀ t, |R|+2 < |t| → A t = 0) ∧
      ∀ t, |t| ≤ R+1 → ∀ x, (A t x)^2/2 = κ - C t x := by
  let L := |R|+1
  let χ : ContDiffBump (0 : ℝ) := ⟨L, L+1, by unfold L; positivity, lt_add_one _⟩
  let A (t x : ℝ) := χ t * √(2 * (κ - C t x))
  have hs : ContDiff ℝ ∞ A.uncurry := by
    have hg : ContDiff ℝ ∞ (fun z : Point => 2 * (κ - C z.1 z.2)) :=
      contDiff_const.mul (contDiff_const.sub hC.smooth)
    exact (χ.contDiff.comp contDiff_fst).mul
      (hg.sqrt (fun z => (mul_pos zero_lt_two (sub_pos.mpr (hκ z.1 z.2))).ne'))
  have hz (t : ℝ) (ht : |R|+2 < |t|) : A t = 0 := by
    have hχ : χ t = 0 := χ.zero_of_le_dist (by
      rw [dist_zero_right,norm_eq_abs]; change L+1 ≤ |t|; unfold L; linarith)
    funext x
    simp [A,hχ]
  refine ⟨A, ⟨hs, fun t x => by simp only [A, hC.periodic t x], |R|+2, hz⟩, hz, ?_⟩
  intro t ht x
  have hχ : χ t = 1 := χ.one_of_mem_closedBall (by
    rw [Metric.mem_closedBall,dist_zero_right,norm_eq_abs]
    exact ht.trans (add_le_add_left (le_abs_self R) _))
  simp only [A, hχ, one_mul, sq_sqrt (mul_pos zero_lt_two (sub_pos.mpr (hκ t x))).le]
  ring

private theorem tested_local {f g : Field} (hf : Continuous f.uncurry)
    (hg : Continuous g.uncurry)
    (φ : PlaneTest) (hφ : UnitTest (fun t x => φ (t,x))) {δ : ℝ}
    (hδ : 0 < δ) (hd : δ ≤ 1) (z : Point) (hz : |z.1| ≤ R)
    (u : Field) (hu : ∀ t, |t| ≤ R+1 → ∀ x, f t x - g t x = u t x) :
    (inducedDistribution f - inducedDistribution g) (φ.rescaled hφ hδ z.1 z.2) =
      testPair u (fun t x => φ (t,x)) δ z.1 z.2 := by
  rw [← inducedDistribution_sub hf hg,
    PlaneTest.induced_rescaled (u := f - g) (hf.sub hg)]
  unfold testPair
  congr 1
  funext t
  congr 1
  funext x
  by_cases ht : t ∈ Icc (z.1 - δ^2) (z.1 + δ^2)
  · have hh : |t| ≤ R+1 := abs_le.mpr (by
      obtain ⟨a,b⟩ := abs_le.mp hz
      constructor <;> nlinarith [ht.1,ht.2])
    rw [Pi.sub_apply, Pi.sub_apply, hu t hh x]
  simp only [hφ.scaledTest_time_zero hδ ht, mul_zero]

/-- Only the displayed columns enter the fixed-strip argument. In
particular, the integrated field may be cut off after the last test. -/
structure Columns (d : Data) (ξ C : Field) : Prop where
  driver : BandKernel ξ
  subtraction : BandKernel C
  potential : ContDiff ℝ ∞ d.Q.uncurry
  columns : ∀ z i, realise d z (unit i) = inducedDistribution (columnValue ξ C d.Q z i)

theorem Columns.continuous_column (h : Columns d ξ C) (z : Point) (i : Basis) :
    Continuous (columnValue ξ C d.Q z i).uncurry := by
  cases i with
  | driver => exact h.driver.smooth.continuous
  | space => exact coordinate_continuous h.driver.smooth.continuous z.1 z.2
  | product => exact ((h.potential.continuous.sub continuous_const).mul
      h.driver.smooth.continuous).sub h.subtraction.smooth.continuous

/-- Passing from the estimates for functions to the three distribution
columns. The positive sector and transport are controlled by the potential. -/
theorem close_of_column_errors (h : Columns d ξ C)
    (hb : Continuous b.uncurry) (hq : Continuous (v-r).uncurry)
    (hA : ∀ t, |t| ≤ R+1 → ∀ x, (A t x)^2/2 = κ - C t x)
    (hh : ParabolicHolder (v-r) (2-β) ε)
    (h₁ : Small b (-β) ε)
    (h₂ : CenteredBound (coordinate b) (1-β) ε)
    (h₃ : CenteredBound (errorProduct d.Q ξ v b r A) (2-2*β) ε) :
    Close R β ε (renorm κ (canonical (ξ+b) (d.Q + (v-r)))) d := by
  refine ⟨?_, ?_⟩
  · change ParabolicHolder (d.Q + (v-r) - d.Q) _ _
    rwa [add_sub_cancel_left]
  intro i φ hφ δ hδ hd z hz
  have hx : Continuous (ξ+b).uncurry := h.driver.smooth.continuous.add hb
  have hy : Continuous (d.Q+(v-r)).uncurry := h.potential.continuous.add hq
  have hu : Continuous (columnValue (ξ+b) (fun _ _ => κ) (d.Q+(v-r)) z i).uncurry := by
    cases i
    · exact hx
    · exact coordinate_continuous hx z.1 z.2
    · exact ((hy.sub continuous_const).mul hx).sub continuous_const
  dsimp only
  rw [canonical_columns hx hy, h.columns]
  have he := tested_local hu (h.continuous_column z i) φ hφ hδ hd z hz
  cases i with
  | driver =>
    rw [he b (fun t _ x => add_sub_cancel_left _ _)]
    exact h₁ _ hφ δ hδ hd z.1 z.2
  | space =>
    rw [he (coordinate b z.1 z.2) (by
      intro t _ x
      simp only [columnValue,coordinate,Pi.add_apply]
      ring)]
    exact h₂.bound _ hφ δ hδ hd z.1 z.2
  | product =>
    rw [he (errorProduct d.Q ξ v b r A z.1 z.2) (by
      intro t ht x
      simp only [columnValue,errorProduct,Pi.add_apply,Pi.sub_apply,hA t ht x]
      ring)]
    exact h₃.bound _ hφ δ hδ hd z.1 z.2

end GPAM.Six.Osc
