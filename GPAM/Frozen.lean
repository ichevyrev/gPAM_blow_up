module

public import GPAM.LocalData

/-!
# The truncated potential on the whole time axis

The cutoff is the dyadic exponent. Each coefficient vanishes at and after
the explosion time, as in the truncations of the driver and centered product.
-/

@[expose] public section
noncomputable section

namespace GPAM

def potentialTerm (F : ℝ → ℝ) (T : ℝ) (j : ℕ) (t y : ℝ) : ℝ :=
  modeCoeff 1 j T t / ((2 : ℝ) ^ j) ^ 2 * per F (2 ^ j * y)

/-- Short name for the truncated potential used in the fixed-angle estimates. -/
abbrev truncW := truncPotential

theorem truncW_eq_sum (F : ℝ → ℝ) (N : ℕ) (T t y : ℝ) :
    truncW F N T t y = ∑ j ∈ Finset.Icc 2 N, potentialTerm F T j t y := rfl

theorem RealBump.continuous_truncW {F f c : ℝ → ℝ} (h : RealBump F f c)
    (N : ℕ) (T : ℝ) : Continuous (truncW F N T).uncurry :=
  (h.smooth_truncPotential N T).continuous

end GPAM
