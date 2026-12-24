module

public import GPAM.SixTests
public import GPAM.FullHeatFormula
public import GPAM.SixIntegration
public import GPAM.SixPeriodic
public import GPAM.JetComposition
public import GPAM.PowerPast
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! # Nonempty ranges of cutoffs and weights -/

@[expose] public section
noncomputable section

open Set Real Filter Topology
open scoped ContDiff
namespace GPAM.Six
open Negative

variable {F f c : ℝ → ℝ} {β γ η T : ℝ} {K : Field}
  {g : ℂ → ℂ}

/-- Every admissible interval of cutoffs and weights is nonempty. -/
theorem exists_range (hb : 1 < β) (hb' : β < 4/3) : ∃ γ η, Range β γ η := by
  obtain ⟨γ,hγ,hγ'⟩ := exists_between (by linarith : β < 2*(2-β))
  obtain ⟨η,hη,hη'⟩ := exists_between (by linarith : 0 < 2-β)
  exact ⟨γ,η,hb,hb',hγ,hγ',hη,hη'⟩

end GPAM.Six
