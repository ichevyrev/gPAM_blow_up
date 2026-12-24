module

public import GPAM.Profile
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Algebra.Order.ToIntervalMod

/-! # Representatives in a spatial period -/

public section

open Real Set Filter Topology
open scoped ContDiff

namespace GPAM

/-- The spatial fundamental interval contains a representative of every periodic value. -/
theorem periodic_representative {E : Type*} {v : ℝ → E}
    (hp : Function.Periodic v (2 * π)) (x : ℝ) :
    ∃ y ∈ Icc 0 (2 * π), v y = v x := by
  have hy := toIcoMod_mem_Ico two_pi_pos 0 x
  rw [zero_add] at hy
  refine ⟨_, Ico_subset_Icc_self hy, ?_⟩
  have he := hp.zsmul (toIcoDiv two_pi_pos 0 x) (toIcoMod two_pi_pos 0 x)
  rw [toIcoMod_add_toIcoDiv_zsmul] at he
  exact he.symm

namespace PeriodicClassical

variable {w : ℝ → ℝ → ℂ} {b S K : ℝ}

end PeriodicClassical
end GPAM
