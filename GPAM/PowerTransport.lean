module

public import GPAM.Powers

/-!
# Weighted convergence of the power re-expansions

The same adjusted potential works for every requested homogeneity. We
lower its Hölder exponent before taking powers, so the weights in the
coefficient estimates are exactly the differences of the new degrees.
-/

public section
noncomputable section

open Real Filter Topology

namespace GPAM.RealBump

open Reconstruction

private theorem lower_holder {Q : ℝ → ℝ → ℝ} {a b C : ℝ}
    (h : ParabolicHolder Q a C) (hC : 0 ≤ C) (hb : 0 ≤ b) (hba : b ≤ a) :
    ParabolicHolder Q b (2 * C) := by
  have hc : C ≤ 2 * C := by linarith
  refine ⟨fun t x => (h.bound t x).trans hc, fun t x s y => ?_⟩
  rcases le_total (parabolicDist t x s y) 1 with hd | hd
  · exact (h.holder t x s y).trans
      (mul_le_mul hc (rpow_le_rpow_of_exponent_ge' (parabolicDist_nonneg _ _ _ _) hd hb hba)
        (rpow_nonneg (parabolicDist_nonneg _ _ _ _) a) (by positivity))
  · exact ((abs_sub _ _).trans (add_le_add (h.bound t x) (h.bound s y))).trans
      ((two_mul C).symm.le.trans (le_mul_of_one_le_right (by positivity) (one_le_rpow hd hb)))

variable {F f c : ℝ → ℝ} {K : ℝ → ℝ → ℝ} {β : ℝ}
    (h : RealBump F f c) (hK : BandKernel K)
include h hK

/-- The Hölder bounds for the adjusted potential in the requested grading. -/
theorem adjusted_holder_lower (T : ℝ) (hβ : 1 < β) (hβ' : β < 2) :
    (∃ C : ℝ, 0 < C ∧ ∀ n, ParabolicHolder (adjustedPotential F f K n T) (2-β) C) ∧
    ∀ ε : ℝ, 0 < ε → ∃ J : ℕ, ∀ m ≥ J, ∀ n ≥ J,
      ParabolicHolder (adjustedPotential F f K n T - adjustedPotential F f K m T) (2-β) ε := by
  obtain ⟨p,hp,hp'⟩ := exists_between (lt_min hβ (by norm_num : (1 : ℝ) < 4/3))
  obtain ⟨hpβ,hu⟩ := lt_min_iff.mp hp'
  obtain ⟨⟨B,hB,hQ⟩,hQC⟩ := h.adjusted_holder_bounds hK T hp hu
  have he := sub_le_sub_left hpβ.le 2
  have hb := sub_nonneg.mpr hβ'.le
  refine ⟨⟨2 * B, by positivity, fun n => lower_holder (hQ n) hB.le hb he⟩, ?_⟩
  intro ε hε
  obtain ⟨J,hJ⟩ := hQC (ε / 2) (half_pos hε)
  exact ⟨J, fun m hm n hn =>
    (lower_holder (hJ m hm n hn) (half_pos hε).le hb he).mono (by linarith)⟩

/-- The limiting re-expansion coefficients satisfy the weighted model
bound. The errors converge uniformly with the very same weights. -/
theorem power_transport (T : ℝ) (hβ : 1 < β) (hβ' : β < 2) (k : ℕ) :
    (∃ A : ℝ, 0 ≤ A ∧ CoefficientBound (Finset.range k) (powerDegree β)
      (powerCoeff (Negative.adjustedLimit F f c K T).Q k) (powerDegree β k) A) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      CoefficientBound (Finset.range k) (powerDegree β)
        (powerCoeff (adjustedPotential F f K n T) k -
          powerCoeff (Negative.adjustedLimit F f c K T).Q k) (powerDegree β k) ε := by
  obtain ⟨⟨B,hB,hQ⟩,hQC⟩ := h.adjusted_holder_lower hK T hβ hβ'
  obtain ⟨⟨A,hA,hb⟩,hc,_⟩ := power_coefficients hB hQ hQC k
  have ht (i : ℕ) (u v s y : ℝ) :
      Tendsto (fun n => powerCoeff (adjustedPotential F f K n T) k i u v s y)
        atTop (𝓝 (powerCoeff (Negative.adjustedLimit F f c K T).Q k i u v s y)) :=
    (((Negative.adjusted_tendsto h hK T u v).sub
      (Negative.adjusted_tendsto h hK T s y)).pow (k-i)).const_mul (k.choose i : ℝ)
  refine ⟨⟨A,hA,fun i hi u v s y hd => ?_⟩, ?_⟩
  · exact le_of_tendsto (ht i u v s y).abs
      (Eventually.of_forall fun n => hb n i hi u v s y hd)
  intro ε hε
  obtain ⟨J,hJ⟩ := hc ε hε
  filter_upwards [eventually_ge_atTop J] with n hn i hi u v s y hd
  apply le_of_tendsto (tendsto_const_nhds.sub (ht i u v s y)).abs
  filter_upwards [eventually_ge_atTop J] with m hm
  exact hJ m hm n hn i hi u v s y hd

end GPAM.RealBump
