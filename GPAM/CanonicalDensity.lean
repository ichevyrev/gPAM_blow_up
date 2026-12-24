module

public import GPAM.WaveApproximation

/-! # A single family of canonical approximations for all noise gradings -/

@[expose] public section
noncomputable section

open Real Filter Topology
namespace GPAM.Six
open Negative

variable {ξ C K : Field} {T β κ R ε : ℝ} {d : Data}

namespace Osc

def tolerance (n : ℕ) : ℝ := 1 / ((n : ℝ)+1)
def grading (n : ℕ) : ℝ := 1 + tolerance n / 4

theorem tolerance_pos (n : ℕ) : 0 < tolerance n := by unfold tolerance; positivity

theorem grading_range (n : ℕ) : 1 < grading n ∧ grading n < 4/3 := by
  have ht := tolerance_pos n
  have hr : tolerance n ≤ 1 :=
    (div_le_iff₀ (by positivity : 0 < (n : ℝ)+1)).mpr (by simp)
  unfold grading
  constructor <;> linarith

theorem eventually_parameters (R : ℝ) (hb : 1 < β) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, R ≤ (n : ℝ) ∧ grading n ≤ β ∧ 2*tolerance n ≤ ε := by
  have ht : Tendsto tolerance atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop R),
    ht.eventually_le_const (by linarith : 0 < β-1), ht.eventually_le_const (half_pos he)]
    with n hn ha hc
  exact ⟨hn, by unfold grading; linarith, by linarith⟩

end Osc

end GPAM.Six
