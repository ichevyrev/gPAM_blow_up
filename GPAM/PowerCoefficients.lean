module

public import GPAM.PowerFields

/-!
# Re-expansion coefficients for powers of the integrated noise

The increment of the integrated noise is bounded both by the Hölder
weight and by a uniform constant. Applying the same power estimate to
these two weights gives the small-scale and box estimates, respectively.
-/

@[expose] public section
noncomputable section

open Real
namespace GPAM.Reconstruction

variable {Q : ℕ → ℝ → ℝ → ℝ} {B p : ℝ}

/-- The degree gap is the Hölder exponent multiplied by the number of
integrated-noise factors replaced by increments. -/
theorem power_degree_weight (p : ℝ) {k i : ℕ} (hi : i ∈ Finset.range k)
    {d : ℝ} (hd : 0 ≤ d) :
    d ^ (powerDegree p k - powerDegree p i) = (d ^ (2 - p)) ^ (k - i) := by
  rw [← rpow_mul_natCast hd, Nat.cast_sub (Finset.mem_range.mp hi).le]
  unfold powerDegree
  congr 1
  ring

private theorem power_difference {x y w η : ℝ} {j : ℕ} (hj : 0 < j) (hw : 0 ≤ w)
    (hη : 0 ≤ η) (hx : |x| ≤ B * w) (hy : |y| ≤ B * w) (hd : |x - y| ≤ η * w) :
    |x ^ j - y ^ j| ≤ η * (j * B ^ (j-1)) * w ^ j := by
  apply (abs_pow_sub_pow_le x y j).trans
  calc
    _ ≤ η * w * j * (B * w) ^ (j-1) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hd (by positivity))
        (pow_le_pow_left₀ (le_max_of_le_left (abs_nonneg _)) (max_le hx hy) _)
        (by positivity) (by positivity)
    _ = _ := by
      rw [mul_pow, show w ^ j = w ^ (j-1) * w by rw [← pow_succ, Nat.sub_add_cancel hj]]
      ring

private def IncrementBound (q : ℝ → ℝ → ℝ) (W : Germ) (B : ℝ) : Prop :=
  ∀ u v s y, |q u v - q s y| ≤ B * W u v s y

private def WeightedBound (c : ℕ → Germ) (W : Germ) (k : ℕ) (A : ℝ) : Prop :=
  ∀ i ∈ Finset.range k, ∀ u v s y, |c i u v s y| ≤ A * W u v s y ^ (k - i)

private theorem power_estimates {W : Germ} (hW : ∀ u v s y, 0 ≤ W u v s y)
    (hB : 0 ≤ B) (hQ : ∀ n, IncrementBound (Q n) W B)
    (hc : ∀ ε : ℝ, 0 < ε → ∃ J : ℕ, ∀ m ≥ J, ∀ n ≥ J,
      IncrementBound (Q n - Q m) W ε) (k : ℕ) :
    (∃ A, 0 ≤ A ∧ ∀ n, WeightedBound (powerCoeff (Q n) k) W k A) ∧
    (∀ ε : ℝ, 0 < ε → ∃ J : ℕ, ∀ m ≥ J, ∀ n ≥ J,
      WeightedBound (powerCoeff (Q n) k - powerCoeff (Q m) k) W k ε) := by
  constructor
  · let f (i : ℕ) := (k.choose i : ℝ) * B ^ (k-i)
    have hf (i : ℕ) (_ : i ∈ Finset.range k) : 0 ≤ f i := by unfold f; positivity
    refine ⟨_, Finset.sum_nonneg hf, fun n i hi u v s y ↦ ?_⟩
    rw [powerCoeff, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_pow]
    calc
      _ ≤ (k.choose i : ℝ) * (B * W u v s y) ^ (k-i) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hQ n u v s y) _)
          (Nat.cast_nonneg _)
      _ = f i * W u v s y ^ (k-i) := by rw [mul_pow, ← mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right (Finset.single_le_sum hf hi)
        (pow_nonneg (hW u v s y) _)
  intro ε hε
  let f (i : ℕ) := (k.choose i : ℝ) * ((↑(k-i) : ℝ) * B ^ (k-i-1))
  have hf (i : ℕ) (_ : i ∈ Finset.range k) : 0 ≤ f i := by unfold f; positivity
  let K := ∑ i ∈ Finset.range k, f i
  have hK : 0 ≤ K := Finset.sum_nonneg hf
  let η := ε / (K + 1)
  have hη : 0 < η := div_pos hε (by positivity)
  obtain ⟨J,hJ⟩ := hc η hη
  refine ⟨J, fun m hm n hn i hi u v s y ↦ ?_⟩
  have hd := hJ m hm n hn u v s y
  simp only [Pi.sub_apply] at hd
  rw [sub_sub_sub_comm] at hd
  have hw := hW u v s y
  have hp := power_difference (Nat.sub_pos_of_lt (Finset.mem_range.mp hi)) hw hη.le
    (hQ n u v s y) (hQ m u v s y) hd
  have hη' : η * f i ≤ ε := by
    calc
      _ ≤ η * (K + 1) := mul_le_mul_of_nonneg_left
        ((Finset.single_le_sum hf hi).trans (le_add_of_nonneg_right zero_le_one)) hη.le
      _ = ε := div_mul_cancel₀ _ (by positivity)
  simp only [Pi.sub_apply, powerCoeff, ← mul_sub, abs_mul, Nat.abs_cast]
  apply (mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (k.choose i))).trans
  exact le_trans (le_of_eq (show _ = η * f i * W u v s y ^ (k-i) by unfold f; ring))
    (mul_le_mul_of_nonneg_right hη' (pow_nonneg hw _))

private theorem WeightedBound.coeff {c : ℕ → Germ} {k : ℕ} {A : ℝ}
    (h : WeightedBound c (fun u v s y ↦ parabolicDist u v s y ^ (2 - p)) k A) :
    CoefficientBound (Finset.range k) (powerDegree p) c (powerDegree p k) A := by
  intro i hi u v s y _
  rw [power_degree_weight p hi (parabolicDist_nonneg _ _ _ _)]
  exact h i hi u v s y

private theorem WeightedBound.box {c : ℕ → Germ} {k : ℕ} {A : ℝ}
    (h : WeightedBound c (fun _ _ _ _ ↦ 1) k A) (s y R : ℝ) :
    BoxCoefficientBound (Finset.range k) c s y R A := by
  intro i hi u v _ _
  simpa only [one_pow, mul_one] using h i hi u v s y

private theorem increment_uniform {q : ℝ → ℝ → ℝ} {a : ℝ} (h : ParabolicHolder q a B) :
    IncrementBound q (fun _ _ _ _ ↦ 1) (2 * B) := by
  intro u v s y
  rw [mul_one, two_mul]
  exact (abs_sub _ _).trans (add_le_add (h.bound u v) (h.bound s y))

/-- Every power has uniformly bounded and Cauchy re-expansion coefficients,
both in the model's weighted norm and on all fixed rectangles. The latter
estimates in fact use only the global supremum bound. -/
theorem power_coefficients (hB : 0 < B) (hQ : ∀ n, ParabolicHolder (Q n) (2-p) B)
    (hc : ∀ ε : ℝ, 0 < ε → ∃ J : ℕ, ∀ m ≥ J, ∀ n ≥ J,
      ParabolicHolder (Q n - Q m) (2-p) ε) (k : ℕ) :
    (∃ A, 0 ≤ A ∧ ∀ n, CoefficientBound (Finset.range k) (powerDegree p)
      (powerCoeff (Q n) k) (powerDegree p k) A) ∧
    (∀ ε : ℝ, 0 < ε → ∃ J : ℕ, ∀ m ≥ J, ∀ n ≥ J,
      CoefficientBound (Finset.range k) (powerDegree p)
        (powerCoeff (Q n) k - powerCoeff (Q m) k) (powerDegree p k) ε) ∧
    (∀ s y R : ℝ, 1 ≤ R → ∃ A, 0 ≤ A ∧ ∀ n,
      BoxCoefficientBound (Finset.range k) (powerCoeff (Q n) k) s y R A) ∧
    (∀ s y R : ℝ, 1 ≤ R → ∀ ε : ℝ, 0 < ε → ∃ J : ℕ, ∀ m ≥ J, ∀ n ≥ J,
      BoxCoefficientBound (Finset.range k)
        (powerCoeff (Q n) k - powerCoeff (Q m) k) s y R ε) := by
  obtain ⟨⟨A,hA,h₁⟩,h₂⟩ := power_estimates (Q := Q)
    (W := fun u v s y ↦ parabolicDist u v s y ^ (2 - p))
    (fun _ _ _ _ ↦ rpow_nonneg (parabolicDist_nonneg _ _ _ _) _)
    hB.le (fun n ↦ (hQ n).holder) (by
      intro ε hε
      obtain ⟨J,hJ⟩ := hc ε hε
      exact ⟨J, fun m hm n hn ↦ (hJ m hm n hn).holder⟩) k
  obtain ⟨⟨D,hD,h₃⟩,h₄⟩ := power_estimates (Q := Q)
    (W := fun _ _ _ _ ↦ 1) (fun _ _ _ _ ↦ zero_le_one)
    (show 0 ≤ 2 * B by positivity) (fun n ↦ increment_uniform (hQ n)) (by
      intro ε hε
      obtain ⟨J,hJ⟩ := hc (ε/2) (half_pos hε)
      refine ⟨J, fun m hm n hn ↦ ?_⟩
      simpa only [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
        using increment_uniform (hJ m hm n hn)) k
  refine ⟨⟨A,hA,fun n ↦ (h₁ n).coeff⟩, ?_,
    fun s y R _ ↦ ⟨D,hD,fun n ↦ (h₃ n).box s y R⟩, ?_⟩
  · intro ε hε
    obtain ⟨J,hJ⟩ := h₂ ε hε
    exact ⟨J,fun m hm n hn ↦ (hJ m hm n hn).coeff⟩
  · intro s y R _ ε hε
    obtain ⟨J,hJ⟩ := h₄ ε hε
    exact ⟨J,fun m hm n hn ↦ (hJ m hm n hn).box s y R⟩

end GPAM.Reconstruction
