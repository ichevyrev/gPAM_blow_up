module

public import GPAM.Scales
public import GPAM.Slices
public import GPAM.Testing

/-!
# Uniform estimates for the two spatial pairings

These are the single-frequency estimates of §3 of `counterexample.tex` with
the amplitude bounds factored out explicitly. Integration in time is still
to be performed, so both estimates retain the spatial slice factor `δ⁻²`.
-/

public section

open Real

namespace GPAM

/-- At frequency `2^j`, both weighted spatial pairings obey the prescribed bounds
for every spatial center, scale and unit test slice. -/
@[expose] def PairingBound (F f c : ℝ → ℝ) (p C : ℝ) (j : ℕ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ y : ℝ, ∀ φ : ℝ → ℝ, UnitSlice φ →
    let n := (2 : ℝ) ^ j
    n * (1 + log n) ^ 2 * |∫ x, per f (n * x) * testSlice δ y φ x| ≤
      C * (δ ^ 2)⁻¹ * δ ^ (-p) ∧
    (1 + log n) ^ 4 * |∫ x, per (fun u => F u * f u - c u) (n * x) * testSlice δ y φ x| ≤
      C * (δ ^ 2)⁻¹ * δ ^ (2 - 2 * p)

private theorem combine_pairing_bounds {a I m b C δ R K : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hbC : b ≤ C) (hm : 0 ≤ m)
    (hI : I ≤ b * (2 / δ ^ 2) * m) (hscale : a * m ≤ R * K) :
    a * I ≤ 2 * C * K * (δ ^ 2)⁻¹ * R := by
  have hC := hb.trans hbC
  calc
    _ ≤ a * (C * (2 / δ ^ 2) * m) := by
      exact mul_le_mul_of_nonneg_left (hI.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hbC (by positivity)) hm)) ha
    _ = C * (2 / δ ^ 2) * (a * m) := by ring
    _ ≤ C * (2 / δ ^ 2) * (R * K) := mul_le_mul_of_nonneg_left hscale (by positivity)
    _ = _ := by ring

namespace RealBump

variable {F f c : ℝ → ℝ} (h : RealBump F f c)
include h

/-- The factor from the spatial profiles is independent of the scalar scale estimates. -/
theorem pairing_bound_of_scale_bounds :
    ∃ B : ℝ, 0 < B ∧ ∀ (p K : ℝ) (j : ℕ),
      (∀ δ : ℝ, 0 < δ →
        let n := (2 : ℝ) ^ j
        n * (1 + log n) ^ 2 * min 1 ((δ * n) ^ 2)⁻¹ ≤ δ ^ (-p) * K ∧
        (1 + log n) ^ 4 * min 1 (δ * n)⁻¹ ≤ δ ^ (2 - 2 * p) * K) →
      PairingBound F f c p (B * K) j := by
  obtain ⟨A, hA, ha⟩ := h.first_test_bound
  obtain ⟨B, hB, hb⟩ := h.second_test_bound
  refine ⟨2 * max A B, by positivity, ?_⟩
  intro p K j hscale δ hδ y φ hφ
  let n := (2 : ℝ) ^ j
  have hn : 0 < n := by positivity
  have hs := hφ.smooth_testSlice δ y
  have hc := hφ.compact_testSlice hδ y
  have h₀ := hφ.integral_testSlice hδ y
  have h₁ := ha n δ hn hδ 2 zero_le_two _ hs hc h₀ (hφ.integral_deriv_deriv_testSlice hδ y)
  have h₂ := hb n δ hn hδ 2 zero_le_two _ (hs.of_le one_le_two) hc h₀
    (hφ.integral_deriv_testSlice hδ y)
  exact ⟨combine_pairing_bounds (by positivity) hA.le (le_max_left A B)
      (by positivity) h₁ (hscale δ hδ).1,
    combine_pairing_bounds (by positivity) hB.le (le_max_right A B)
      (by positivity) h₂ (hscale δ hδ).2⟩

end RealBump
end GPAM
