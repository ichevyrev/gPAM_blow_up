module

public import GPAM.Coherence

/-!
# A uniform reconstruction estimate for smooth approximations

The initial order-one bound may depend on the smooth approximation.
After repeated subdivision, the cost of this bound is multiplied by
a geometric factor tending to zero. Only re-expansions enter the result.
-/

@[expose] public section
noncomputable section

open Real Filter Topology

namespace GPAM.Reconstruction

/-- Subdivision of the support into rectangles of relative parabolic
scale `1/L`. The cost `A` is independent of the subdivision ratio. -/
def Splits (A : ℝ) : Prop :=
  ∀ L : ℕ, 1 ≤ L → ∀ φ : ℝ → ℝ → ℝ, UnitTest φ → ∀ δ : ℝ, 0 < δ → ∀ s y : ℝ,
    ∃ (m : ℕ) (u v : ℕ → ℝ) (ψ : ℕ → ℝ → ℝ → ℝ), m ≤ 9 * L^3 ∧
      (∀ i ∈ Finset.range m, |u i - s| ≤ δ^2 ∧ |v i - y| ≤ δ ∧ UnitTest (ψ i)) ∧
      ∀ g : ℝ → ℝ → ℝ, Continuous g.uncurry →
        testPair g φ δ s y = A / (L:ℝ)^3 *
          ∑ i ∈ Finset.range m, testPair g (ψ i) (δ / L) (u i) (v i)

variable {a A B C D : ℝ} {L : ℕ} {G : ℝ → ℝ → ℝ → ℝ → ℝ}

/-- The two contraction factors correspond to the required regularity
and the starting order-one bound, respectively. -/
theorem exists_ratio (A : ℝ) (ha : 0 < a) :
    ∃ L : ℕ, 2 ≤ L ∧ 18 * A ≤ (L : ℝ) ^ a ∧ 18 * A ≤ (L : ℝ) := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  exact ((eventually_ge_atTop 2).and
    ((((tendsto_rpow_atTop ha).comp ht).eventually (eventually_ge_atTop (18 * A))).and
      (ht.eventually (eventually_ge_atTop (18 * A))))).exists

theorem abs_subdivision {m : ℕ} {w : ℕ → ℝ}
    (hA : 0 < A) (hL : (0 : ℝ) < L) (hm : m ≤ 9 * L ^ 3)
    (hB : 0 ≤ B) (hw : ∀ i ∈ Finset.range m, |w i| ≤ B) :
    |A / (L:ℝ)^3 * ∑ i ∈ Finset.range m, w i| ≤ 9 * A * B := by
  have hm' : (m:ℝ) ≤ 9 * (L:ℝ)^3 := by exact_mod_cast hm
  rw [abs_mul, abs_of_pos (by positivity : 0 < A / (L:ℝ)^3)]
  calc
    _ ≤ A / (L:ℝ)^3 * ∑ _ ∈ Finset.range m, B :=
      mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum hw)) (by positivity)
    _ ≤ A / (L:ℝ)^3 * (9 * (L:ℝ)^3 * B) := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm' hB) (by positivity)
    _ = _ := by field_simp

private theorem contract {δ : ℝ} (hA : 0 < A) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hδ : 0 < δ) (hL : (0 : ℝ) < L) (hp : 18 * A ≤ (L:ℝ)^a) (hl : 18 * A ≤ (L:ℝ)) :
    9 * A * (C * δ^a + (18 * A * C * (δ / (L:ℝ))^a + D * (δ / L))) ≤
      18 * A * C * δ^a + (D * (1/2)) * δ := by
  have h₁ : 18 * A * C * (δ / (L:ℝ))^a ≤ C * δ^a := by
    rw [div_rpow hδ.le hL.le, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    calc
      _ = C * δ^a * (18 * A) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hp (by positivity)
  have h₂ : 9 * A * (D * (δ / (L:ℝ))) ≤ D * (1/2) * δ := by
    rw [← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ hL]
    calc
      _ = D * (1/2) * δ * (18 * A) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hl (by positivity)
  linarith only [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 9 * A by positivity), h₂]

/-- At each step the old error is halved, irrespective of how large the
Lipschitz constant of the smooth diagonal-vanishing field was. -/
theorem Splits.estimate_on (h : Splits A) (hA : 0 < A)
    (hL : 1 ≤ L) (hp : 18 * A ≤ (L:ℝ)^a) (hl : 18 * A ≤ (L:ℝ))
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hc : ∀ s y, Continuous (G s y).uncurry)
    (P : ℝ → ℝ → ℝ → Prop)
    (step : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ s y, P δ s y → ∀ u v,
      |u - s| ≤ δ^2 → |v - y| ≤ δ → P (δ / L) u v)
    (hG : ∀ φ : ℝ → ℝ → ℝ, UnitTest φ → ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ s y, P δ s y →
      ∀ u v, |u - s| ≤ δ^2 → |v - y| ≤ δ → |testPair (G s y - G u v) φ (δ/L) u v| ≤ C * δ ^ a)
    (h₁ : ∀ φ : ℝ → ℝ → ℝ, UnitTest φ → ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ s y, P δ s y →
      |testPair (G s y) φ δ s y| ≤ D * δ) :
    ∀ φ : ℝ → ℝ → ℝ, UnitTest φ → ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ s y, P δ s y →
      |testPair (G s y) φ δ s y| ≤ 18 * A * C * δ^a := by
  have hL' : (0:ℝ) < L := by exact_mod_cast hL
  have iter (n : ℕ) : ∀ φ : ℝ → ℝ → ℝ, UnitTest φ → ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ s y, P δ s y →
      |testPair (G s y) φ δ s y| ≤ 18 * A * C * δ^a + D * (1/2)^n * δ := by
    induction n with
    | zero =>
      intro φ hφ δ hδ hd s y hz
      simpa only [pow_zero, mul_one] using
        (h₁ φ hφ δ hδ hd s y hz).trans
          (le_add_of_nonneg_left (by positivity : 0 ≤ 18 * A * C * δ^a))
    | succ n ih =>
      intro φ hφ δ hδ hd s y hz
      obtain ⟨m,u,v,ψ,hm,hu,he⟩ := h L hL φ hφ δ hδ s y
      have hδ' : 0 < δ / (L:ℝ) := by positivity
      have hd' : δ / (L:ℝ) ≤ 1 := (div_le_iff₀ hL').mpr
        (by rw [one_mul]; exact hd.trans (by exact_mod_cast hL))
      rw [he _ (hc _ _), pow_succ _ n, ← mul_assoc D]
      refine le_trans ?_ (contract (D := D * (1/2)^n) hA hC (by positivity) hδ hL' hp hl)
      apply abs_subdivision hA hL' hm (by positivity)
      intro i hi
      obtain ⟨hs,hy,hψ⟩ := hu i hi
      have hb := hG _ hψ δ hδ hd s y hz _ _ hs hy
      rw [testPair_sub (hc _ _) (hc _ _) hψ hδ'] at hb
      refine le_trans ?_ (add_le_add hb (ih _ hψ _ hδ' hd' (u i) (v i)
        (step δ hδ hd s y hz _ _ hs hy)))
      simpa only [sub_zero] using abs_sub_le
        (testPair (G s y) (ψ i) (δ / L) (u i) (v i))
        (testPair (G (u i) (v i)) (ψ i) (δ / L) (u i) (v i)) 0
  intro φ hφ δ hδ hd s y hz
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1:ℝ)/2 < 1)
  simpa only [mul_zero, zero_mul, add_zero] using ge_of_tendsto
    (((ht.const_mul D).mul_const δ).const_add (18 * A * C * δ^a))
      (Eventually.of_forall fun n => iter n φ hφ δ hδ hd s y hz)

/-- The uniform version used for powers of the integrated noise. -/
theorem Splits.estimate (h : Splits A) (hA : 0 < A)
    (hL : 1 ≤ L) (hp : 18 * A ≤ (L:ℝ)^a) (hl : 18 * A ≤ (L:ℝ))
    (hC : 0 ≤ C) (hG : Coherent G a L C) (hD : 0 ≤ D) (h₁ : CenteredBound G 1 D) :
    CenteredBound G a (18 * A * C) := by
  refine ⟨h₁.continuous,fun φ hφ δ hδ hd s y => h.estimate_on hA hL hp hl hC hD
    h₁.continuous (fun _ _ _ => True) (by intros; trivial)
    (fun ψ hψ r hr hr' u v _ => hG ψ hψ r hr hr' u v) ?_ φ hφ δ hδ hd s y trivial⟩
  intro ψ hψ r hr hr' u v _
  simpa only [Real.rpow_one] using h₁.bound ψ hψ r hr hr' u v

/-- In a compact region only the estimates on a fixed enlargement enter.
The displacement of all subsequent centers at scale δ is at most 4δ. -/
theorem Splits.local_estimate (h : Splits A) (hA : 0 < A)
    (hL : 2 ≤ L) (hp : 18 * A ≤ (L:ℝ)^a) (hl : 18 * A ≤ (L:ℝ))
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hc : ∀ s y, Continuous (G s y).uncurry) (r w : ℝ)
    (hG : ∀ φ : ℝ → ℝ → ℝ, UnitTest φ → ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∀ s y, parabolicDist s y r w ≤ 4 → ∀ u v, |u - s| ≤ δ^2 → |v - y| ≤ δ →
        |testPair (G s y - G u v) φ (δ/L) u v| ≤ C * δ ^ a)
    (h₁ : ∀ φ : ℝ → ℝ → ℝ, UnitTest φ → ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∀ s y, parabolicDist s y r w ≤ 4 → |testPair (G s y) φ δ s y| ≤ D * δ)
    {φ : ℝ → ℝ → ℝ} (hφ : UnitTest φ) {δ : ℝ} (hδ : 0 < δ) (hd : δ ≤ 1) :
    |testPair (G r w) φ δ r w| ≤ 18 * A * C * δ^a := by
  let P (d s y : ℝ) := parabolicDist s y r w + 4*d ≤ 4
  have hm {d s y : ℝ} (hd : 0 < d) (hz : P d s y) : parabolicDist s y r w ≤ 4 :=
    (le_add_of_nonneg_right (by positivity)).trans hz
  refine h.estimate_on hA (by omega) hp hl hC hD hc P ?_
    (fun ψ hu d hx hy s y hz => hG ψ hu d hx hy s y (hm hx hz))
    (fun ψ hu d hx hy s y hz => h₁ ψ hu d hx hy s y (hm hx hz)) _ hφ δ hδ hd r w ?_
  · intro d hd _ s y hz u v ht hx
    have hL' : (2:ℝ) ≤ L := by exact_mod_cast hL
    have hhalf : d / (L:ℝ) ≤ d/2 := div_le_div_of_nonneg_left hd.le (by norm_num) hL'
    have htime : √|u-r| ≤ d + √|s-r| := by
      apply sqrt_le_iff.mpr
      refine ⟨by positivity, (abs_sub_le u s r).trans ?_⟩
      nlinarith [sq_sqrt (abs_nonneg (s-r)), mul_nonneg hd.le (sqrt_nonneg |s-r|)]
    unfold P parabolicDist at hz ⊢
    linarith [abs_sub_le v y w]
  · simp only [P, parabolicDist, sub_self, abs_zero, sqrt_zero]
    linarith

end GPAM.Reconstruction
