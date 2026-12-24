module

public import GPAM.WaveBasic

/-! # The mixed terms of the oscillatory approximation -/

@[expose] public section
noncomputable section

open Real Filter MeasureTheory
namespace GPAM.Six.Osc
open Negative

variable {u v Q : Negative.Field} {β B C a ε : ℝ}

/-- The smooth increment gains a factor of the scale. This version
uses the testing norm restricted to scales at most one. -/
theorem Small.increment (h : Small u (-β) C) (hc : Continuous u.uncurry)
    (hq : DerivativeBound Q B) (hB : 0 < B) (hC : 0 ≤ C) (hβ : 1 < β) :
    CenteredBound (fun s y t x => (Q t x - Q s y) * u t x)
      (2-2*β) (8*B*C) := by
  refine ⟨fun _ _ => (hq.continuous.sub continuous_const).mul hc, ?_⟩
  intro φ hφ δ hδ hd s y
  let ψ (t x : ℝ) := scaledIncrement Q B δ s y t x * φ t x
  have hψ : UnitTest ψ := hq.scaled_unitTest hB hδ hd s y hφ
  have he (t x : ℝ) : (Q t x - Q s y) * u t x * scaledTest φ δ s y t x =
      8 * B * δ * (u t x * scaledTest ψ δ s y t x) := by
    unfold scaledTest testSlice ψ scaledIncrement
    rw [mul_div_cancel₀ _ (sq_pos_of_pos hδ).ne', mul_div_cancel₀ _ hδ.ne',
      add_sub_cancel, add_sub_cancel]
    field_simp
  have hp : testPair (fun t x => (Q t x - Q s y) * u t x) φ δ s y =
      8 * B * δ * testPair u ψ δ s y := by
    unfold testPair
    simp_rw [he, integral_const_mul]
  rw [hp, abs_mul, abs_of_pos (by positivity : 0 < 8 * B * δ)]
  refine (mul_le_mul_of_nonneg_left (h ψ hψ δ hδ hd s y)
    (by positivity : 0 ≤ 8*B*δ)).trans ?_
  calc
    _ = 8*B*C * δ ^ (1 + -β) := by rw [rpow_add hδ, rpow_one]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_exponent_ge hδ hd (by linarith)) (by positivity)

theorem Small.coordinate (h : Small u (-β) C) (hc : Continuous u.uncurry) :
    CenteredBound (GPAM.coordinate u) (1-β) (8*C) := by
  refine ⟨coordinate_continuous hc, ?_⟩
  intro φ hφ δ hδ hd s y
  rw [coordinate_pair _ _ hδ, abs_mul, abs_of_pos (by positivity : 0 < 8 * δ)]
  refine (mul_le_mul_of_nonneg_left (h _ hφ.weighted δ hδ hd s y)
    (by positivity)).trans_eq ?_
  rw [sub_eq_add_neg, Real.rpow_add hδ, Real.rpow_one]
  ring

theorem Small.freeze {n : ℕ}
    (h : Small (fun t x => u t x / (n:ℝ)) a C)
    (hc : Continuous u.uncurry) (hv : ∀ t x, |v t x| ≤ B) :
    CenteredBound (fun s y t x => wave v n s y * u t x) a (B*C) := by
  refine ⟨fun _ _ => continuous_const.mul hc, ?_⟩
  intro φ hφ δ hδ hd s y
  have he : testPair (fun t x => wave v n s y * u t x) φ δ s y =
      (v s y * cos (n*y)) * testPair (fun t x => u t x / (n:ℝ)) φ δ s y := by
    rw [testPair, testPair, ← integral_const_mul]
    congr 1
    funext t
    rw [← integral_const_mul]
    congr 1
    funext x
    unfold wave
    ring
  rw [he, abs_mul, abs_mul, mul_assoc B]
  exact mul_le_mul ((mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans (hv s y))
    (h φ hφ δ hδ hd s y) (abs_nonneg _) ((abs_nonneg _).trans (hv s y))

theorem small_increment_times_bounded (hp : a ≤ 0) (hε : 0 ≤ ε) (hB : 0 ≤ B)
    (hq : Continuous Q.uncurry) (hu : Continuous u.uncurry)
    (hb : ∀ t x, |Q t x| ≤ ε) (hu' : ∀ t x, |u t x| ≤ B) :
    CenteredBound (fun s y t x => (Q t x - Q s y) * u t x) a (4*((ε+ε)*B)) := by
  refine ⟨fun _ _ => (hq.sub continuous_const).mul hu, ?_⟩
  intro φ hφ δ hδ hd s y
  refine Small.of_bound hp (by positivity : 0 ≤ (ε+ε)*B) ?_ φ hφ δ hδ hd s y
  intro t x
  rw [abs_mul]
  exact mul_le_mul ((abs_sub ..).trans (add_le_add (hb t x) (hb s y))) (hu' t x)
    (abs_nonneg _) (by positivity)

/-- The four cancellations in the difference of the centred products.
The remainder r is subtracted from the wave to obtain its true integrated
coordinate. -/
def errorProduct (Q ξ v b r A : Negative.Field) (s y t x : ℝ) : ℝ :=
  ((Q t x + (v t x - r t x)) - (Q s y + (v s y - r s y))) * (ξ t x + b t x)
    - (A t x)^2/2 - (Q t x - Q s y) * ξ t x

theorem error_estimate {ξ b r A : Negative.Field} {n : ℕ}
    (hβ : 1 < β) (hB : 0 < B) (he : 0 < ε)
    (hc : Continuous ξ.uncurry) (hb : Continuous b.uncurry)
    (hv : Continuous (wave A n).uncurry) (ha : Continuous A.uncurry)
    (hQ : DerivativeBound Q B) (hr : DerivativeBound r B)
    (hξ : ∀ t x, |ξ t x| ≤ B) (hA : ∀ t x, |A t x| ≤ B)
    (hq : ∀ t x, |(wave A n - r) t x| ≤ ε)
    (h₁ : Small b (-β) ε)
    (h₂ : Small (fun t x => b t x / (n:ℝ)) (2-2*β) ε)
    (h₃ : Small (fun t x => wave A n t x * b t x - (A t x)^2/2) (2-2*β) ε) :
    CenteredBound (errorProduct Q ξ (wave A n) b r A) (2-2*β) ((25*B+1)*ε) := by
  have h₄ : CenteredBound (fun _ _ t x => wave A n t x * b t x - (A t x)^2/2)
      (2-2*β) ε := ⟨fun _ _ => (hv.mul hb).sub ((ha.pow 2).div_const 2), h₃⟩
  have h₅ := small_increment_times_bounded (Q := wave A n - r) (a := 2-2*β) (by linarith)
    he.le hB.le (hv.sub hr.continuous) hc hq hξ
  have h := ((((h₁.increment hb hQ hB he.le hβ).sub
    (h₁.increment hb hr hB he.le hβ)).add h₅).add h₄).sub (h₂.freeze hb hA)
  convert h using 1
  · funext s y t x
    simp only [errorProduct, Pi.add_apply, Pi.sub_apply]
    ring
  · ring

end GPAM.Six.Osc
