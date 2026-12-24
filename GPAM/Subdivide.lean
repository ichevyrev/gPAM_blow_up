module

public import GPAM.Grid
public import GPAM.Child

/-!
# Subdivision of a parabolic test

We tile time at mesh `1/L²` and space at mesh `1/L`. The two partition sums
are constant on the parent support, so after normalization the resulting
family of at most `9 L³` tests gives an exact decomposition of the pairing.
-/

@[expose] public section

noncomputable section

open Set

namespace GPAM.Reconstruction

private theorem sum_rect {M N : ℕ} (hN : 0 < N) (f : ℕ → ℕ → ℝ) :
    (∑ k ∈ Finset.range (M * N), f (k / N) (k % N)) =
      ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range N, f i j := by
  rw [← Finset.sum_product']
  apply Finset.sum_bij (fun k _ ↦ (k / N, k % N))
  · intro k hk
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr
      ((Nat.div_lt_iff_lt_mul hN).mpr (Finset.mem_range.mp hk)),
      Finset.mem_range.mpr (Nat.mod_lt k hN)⟩
  · intro i _ j _ he
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj he
    exact (Nat.div_add_mod i N).symm.trans (by rw [h₁, h₂, Nat.div_add_mod])
  · rintro ⟨i, j⟩ h
    obtain ⟨hi, hj⟩ := Finset.mem_product.mp h
    have hj' := Finset.mem_range.mp hj
    have hd : (j + N * i) / N = i := by
      rw [Nat.add_mul_div_left _ _ hN, Nat.div_eq_of_lt hj', zero_add]
    refine ⟨j + N * i, Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul hN).mp ?_), ?_⟩
    · rw [hd]
      exact Finset.mem_range.mp hi
    · rw [hd, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj']
  · exact fun _ _ ↦ rfl

private theorem tile_sum {A : ℝ} {w : ℝ → ℝ}
    (hw : ∀ L : ℕ, 1 ≤ L → ∀ u ∈ Icc (-1 : ℝ) 1,
      (∑ i ∈ Finset.range (2 * L + 1), w ((L : ℝ) * (u - node L i))) = A)
    {L : ℕ} (hL : 1 ≤ L) {t x : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1)
    (hx : x ∈ Icc (-1 : ℝ) 1) :
    (∑ k ∈ Finset.range ((2 * L ^ 2 + 1) * (2 * L + 1)),
      w ((L : ℝ) ^ 2 * (t - node (L ^ 2) (k / (2 * L + 1)))) *
        w ((L : ℝ) * (x - node L (k % (2 * L + 1))))) = A * A := by
  have he := hw (L ^ 2) (one_le_pow₀ hL) t ht
  rw [Nat.cast_pow] at he
  rw [sum_rect (by positivity : 0 < 2 * L + 1)
    (fun i j ↦ w ((L : ℝ) ^ 2 * (t - node (L ^ 2) i)) * w ((L : ℝ) * (x - node L j))),
    ← Finset.sum_mul_sum, he, hw L hL x hx]

private theorem node_shift {L i : ℕ} (hL : 1 ≤ L) (hi : i ∈ Finset.range (2 * L + 1))
    (s : ℝ) {r : ℝ} (hr : 0 ≤ r) : |s + r * node L i - s| ≤ r := by
  rw [add_sub_cancel_left, abs_mul, abs_of_nonneg hr]
  exact mul_le_of_le_one_right hr (abs_le.mpr (node_mem hL hi))

/-- Exact subdivision into normalized tests at any finer integer resolution.
The centers stay in the original parabolic rectangle and the total absolute
weight is at most `9 * A`, independently of the resolution. -/
theorem subdivide :
    ∃ A : ℝ, 0 < A ∧ ∀ L : ℕ, 1 ≤ L → ∀ φ : ℝ → ℝ → ℝ, UnitTest φ →
      ∀ δ : ℝ, 0 < δ → ∀ s y : ℝ,
      ∃ (m : ℕ) (u v : ℕ → ℝ) (ψ : ℕ → ℝ → ℝ → ℝ), m ≤ 9 * L ^ 3 ∧
        (∀ i ∈ Finset.range m, |u i - s| ≤ δ ^ 2 ∧ |v i - y| ≤ δ ∧ UnitTest (ψ i)) ∧
        ∀ g : ℝ → ℝ → ℝ, Continuous g.uncurry →
          testPair g φ δ s y = A / (L : ℝ) ^ 3 *
            ∑ i ∈ Finset.range m, testPair g (ψ i) (δ / L) (u i) (v i) := by
  obtain ⟨A, w, hA, hw, htile⟩ := exists_tile
  refine ⟨4 / (A * A), by positivity, ?_⟩
  intro L hL φ hφ δ hδ s y
  have hL' : 1 ≤ (L : ℝ) := by exact_mod_cast hL
  have hp := zero_lt_one.trans_le hL'
  let M := 2 * L ^ 2 + 1
  let N := 2 * L + 1
  have hN : 0 < N := by unfold N; positivity
  let a (k : ℕ) := node (L ^ 2) (k / N)
  let b (k : ℕ) := node L (k % N)
  let u (k : ℕ) := s + δ ^ 2 * a k
  let v (k : ℕ) := y + δ * b k
  let ψ (k : ℕ) := child φ w L (a k) (b k)
  have hc (k : ℕ) : UnitTest (ψ k) := unit_child hφ hw hL' _ _
  refine ⟨M * N, u, v, ψ, ?_, ?_, ?_⟩
  · calc
      M * N ≤ 3 * L ^ 2 * (3 * L) := by
        apply Nat.mul_le_mul
        · unfold M
          have : 1 ≤ L ^ 2 := one_le_pow₀ hL
          omega
        · unfold N
          omega
      _ = 9 * L ^ 3 := by ring
  · intro k hk
    exact ⟨node_shift (one_le_pow₀ hL) (Finset.mem_range.mpr
      ((Nat.div_lt_iff_lt_mul hN).mpr (Finset.mem_range.mp hk))) s (sq_nonneg δ),
      node_shift hL (Finset.mem_range.mpr (Nat.mod_lt k hN)) y hδ.le, hc k⟩
  · refine testPair_of_split (div_pos hδ hp) (fun k _ ↦ hc k) ?_
    intro t x
    simp only [u, v, ψ, scaled_child φ w hp hδ, ← Finset.mul_sum]
    by_cases hz : scaledTest φ δ s y t x = 0
    · simp [hz]
    have hn : φ ((t - s) / δ ^ 2) ((x - y) / δ) ≠ 0 := (mul_ne_zero_iff.mp hz).2
    have ht : (t - s) / δ ^ 2 ∈ Icc (-1 : ℝ) 1 := by
      by_contra ht
      exact hn (by rw [hφ.time_support _ ht]; rfl)
    have hx := (hφ.slice _).support (subset_tsupport _ hn)
    unfold a b M N
    rw [tile_sum htile hL ht hx]
    field_simp

end GPAM.Reconstruction
