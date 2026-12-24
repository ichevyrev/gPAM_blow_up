module

public import GPAM.SixCounterexample

/-! # Carrier and testing conventions for the canonical approximation -/

@[expose] public section
noncomputable section

open Real Filter
open scoped ContDiff
namespace GPAM.Six.Osc
open Negative

/-- A fixed amplitude and a positive integer frequency. -/
def wave (A : Field) (n : ℕ) (t x : ℝ) : ℝ :=
  A t x / (n : ℝ) * cos (n * x)

/-- Testing with the model's range of scales. -/
def Small (u : Field) (p ε : ℝ) : Prop :=
  ∀ φ : Field, UnitTest φ → ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ s y : ℝ,
    |testPair u φ δ s y| ≤ ε * δ ^ p

/-- Compact-time convolution on the cover, integrating over one period. -/
def conv (K u : Field) (t x : ℝ) : ℝ :=
  ∫ p in (Set.univ : Set ℝ) ×ˢ Set.Icc (0:ℝ) (2 * π),
    K (t - p.1) (x - p.2) * u p.1 p.2

end GPAM.Six.Osc
