module

public import GPAM.Spacetime

/-! The spatial testing convention of §3 on the periodic cover. -/
@[expose] public section
noncomputable section

open MeasureTheory Real
namespace GPAM

def spatialTest (δ y : ℝ) (φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  δ⁻¹ * φ ((x-y)/δ)

def spatialPair (g φ : ℝ → ℝ) (δ y : ℝ) : ℝ :=
  ∫ x, g x * spatialTest δ y φ x

theorem spatialTest_eq {δ : ℝ} (hd : 0 < δ) (y : ℝ) (φ : ℝ → ℝ) :
    spatialTest δ y φ = fun x => δ^2 * testSlice δ y φ x := by
  funext x
  unfold spatialTest testSlice
  field_simp

theorem spatialPair_eq {δ : ℝ} (hd : 0 < δ) (y : ℝ) (g φ : ℝ → ℝ) :
    spatialPair g φ δ y = δ^2 * ∫ x, g x * testSlice δ y φ x := by
  rw [spatialPair, spatialTest_eq hd, ← integral_const_mul]
  congr 1
  funext x
  ring

/-- The uniform-in-time spatial test bound at every scale up to one.
The actual truncations are smooth. Their uniform limits supply continuous
representatives for the time-essential-supremum norm. -/
def SpatialBound (u : ℝ → ℝ → ℝ) (a B : ℝ) : Prop :=
  ∀ (t : ℝ) (φ : ℝ → ℝ), UnitSlice φ → ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ y,
    |spatialPair (u t) φ δ y| ≤ B * δ ^ a

end GPAM
