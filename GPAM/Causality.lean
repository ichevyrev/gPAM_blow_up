module

public import GPAM.HeatBounds
public import GPAM.Blowup

/-! Agreement in the whole past, including the time integral in Q. -/

@[expose] public section
noncomputable section

open Real Filter Set Topology

namespace GPAM

variable {F f c : ℝ → ℝ} {T t : ℝ}

theorem heatPotential_sum (F : ℝ → ℝ) (N : ℕ) (T t x : ℝ) :
    heatPotential F N T t x = ∑ j ∈ Finset.Icc 2 N,
      (potentialTerm F T j t x + Heat.component F T j t x) := by
  rw [Finset.sum_add_distrib]
  rfl

theorem heatPotential_zero (F : ℝ → ℝ) (T : ℝ) :
    ∃ b : ℝ, b < T ∧ ∀ t < b, ∀ N x, heatPotential F N T t x = 0 := by
  have hp : 0 < log 2 := log_pos (by norm_num)
  refine ⟨T - (log 2)⁻¹, sub_lt_self _ (by positivity), ?_⟩
  intro t ht N x
  rw [heatPotential_sum]
  apply Finset.sum_eq_zero
  intro j hj
  have hj' := (Finset.mem_Icc.mp hj).1
  have hz : ∀ s ≤ t, s ∉ tsupport (modeCoeff 1 j T) := by
    intro s hs h
    have hl := (tsupport_modeCoeff_subset zero_lt_one hj' T h).1
    rw [log_pow] at hl
    have hm : log 2 ≤ (j : ℝ) * log 2 - log 2 := by
      have h₂ : (2 : ℝ) ≤ j := by exact_mod_cast hj'
      nlinarith
    have hi := one_div_le_one_div_of_le hp hm
    simp only [one_div] at hi
    linarith
  rw [Heat.component_zero hz, potentialTerm, image_eq_zero_of_notMem_tsupport (hz t le_rfl),
    zero_div, zero_mul, add_zero]

theorem heatPotential_stable (ht : t < T) (F : ℝ → ℝ) :
    ∃ J : ℕ, ∀ N ≥ J, ∀ s ≤ t, heatPotential F N T s = heatPotential F J T s := by
  obtain ⟨J, hJ⟩ := eventually_atTop.1 (eventually_modeCoeff_past_zero (k := 1) zero_lt_one ht)
  refine ⟨J, fun N hN s hs => ?_⟩
  funext x
  rw [heatPotential_sum, heatPotential_sum]
  symm
  apply Finset.sum_subset (Finset.Icc_subset_Icc le_rfl hN)
  intro j hj hj'
  have hjJ : J ≤ j := le_of_lt (lt_of_not_ge fun h =>
    hj' (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, h⟩))
  have hz : ∀ u ≤ s, u ∉ tsupport (modeCoeff 1 j T) :=
    fun u hu => hJ j hjJ u (hu.trans hs)
  rw [Heat.component_zero hz, potentialTerm, image_eq_zero_of_notMem_tsupport (hz s le_rfl),
    zero_div, zero_mul, add_zero]

end GPAM
