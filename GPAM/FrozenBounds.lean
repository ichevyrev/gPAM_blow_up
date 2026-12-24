module

public import GPAM.FrozenModes
public import GPAM.Limits

/-!
# Testing the product at a common time

The spatial position of the potential is arbitrary and fixed. Though individual
frequencies of the driver interact with a truncated potential, each mode becomes
constant in the cutoff after one extra dyadic step. This controls both tails.
-/

@[expose] public section
noncomputable section

open Real

namespace GPAM

def frozenProduct (F f : ℝ → ℝ) (N : ℕ) (T y t x : ℝ) : ℝ :=
  truncW F N T t y * truncNoise f N T t x

theorem frozenProduct_eq_sum (F f : ℝ → ℝ) (N : ℕ) (T y : ℝ) :
    frozenProduct F f N T y = fun t x => ∑ j ∈ Finset.Icc 2 N, frozenMode F f N T y j t x := by
  funext t x
  rw [frozenProduct, truncNoise, Finset.mul_sum]
  rfl

namespace RealBump

variable {F f c : ℝ → ℝ} (h : RealBump F f c) {p : ℝ}
include h

theorem continuous_frozenProduct (N : ℕ) (T y : ℝ) :
    Continuous (frozenProduct F f N T y).uncurry := by
  have hc : Continuous (fun z : ℝ × ℝ => (z.1, y)) := continuous_fst.prodMk continuous_const
  exact ((h.continuous_truncW N T).comp hc).mul (h.smooth_truncNoise N T).continuous

theorem frozen_bounds (hp : 1 < p) (hp' : p < 4 / 3) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T y : ℝ) (N : ℕ),
      TestBound (frozenProduct F f N T y) (2 - 2 * p) C := by
  obtain ⟨M, hM, hm, hb⟩ := h.summable_frozen_bounds hp hp'
  refine ⟨1 + ∑' j, M j, add_pos_of_pos_of_nonneg zero_lt_one (tsum_nonneg hm), ?_⟩
  intro T y N
  rw [frozenProduct_eq_sum]
  refine (TestBound.sum (M := M)
    (fun _ hj => h.continuous_frozenMode N T y (Finset.mem_Icc.mp hj).1)
    (fun j hj => hb N T y j (Finset.mem_Icc.mp hj).1)).mono ?_
  exact (hM.sum_le_tsum _ (fun j _ => hm j)).trans (le_add_of_nonneg_left zero_le_one)

private theorem frozen_tail {M : ℕ → ℝ} {S : Finset ℕ} {ε : ℝ}
    (htail : ∀ R : Finset ℕ, Disjoint R S → ‖∑ j ∈ R, M j‖ < ε)
    (T y : ℝ) {N : ℕ} (hN : S.sup id + 1 ≤ N)
    (hb : ∀ j : ℕ, 2 ≤ j → TestBound (frozenMode F f N T y j) (2 - 2 * p) (M j))
    {φ : ℝ → ℝ → ℝ} (hφ : UnitTest φ) {δ : ℝ} (hδ : 0 < δ) (s z : ℝ) :
    |testPair (frozenProduct F f N T y) φ δ s z -
      ∑ j ∈ Finset.Icc 2 (S.sup id), testPair (frozenMode F f (j + 1) T y j) φ δ s z| ≤
        ε * δ ^ (2 - 2 * p) := by
  let R := Finset.Icc 2 N \ Finset.Icc 2 (S.sup id)
  have hj : ∀ j ∈ R, 2 ≤ j := fun _ h => (Finset.mem_Icc.mp (Finset.mem_sdiff.mp h).1).1
  have hd : Disjoint R S := by
    refine Finset.disjoint_left.mpr fun j hr hs => (Finset.mem_sdiff.mp hr).2 ?_
    exact Finset.mem_Icc.mpr ⟨hj j hr, Finset.le_sup (f := id) hs⟩
  have hsub : Finset.Icc 2 (S.sup id) ⊆ Finset.Icc 2 N :=
    Finset.Icc_subset_Icc le_rfl (Nat.le_of_succ_le hN)
  have he : (∑ j ∈ Finset.Icc 2 (S.sup id), testPair (frozenMode F f (j + 1) T y j) φ δ s z) =
      ∑ j ∈ Finset.Icc 2 (S.sup id), testPair (frozenMode F f N T y j) φ δ s z := by
    refine Finset.sum_congr rfl fun j hmem => ?_
    rw [frozenMode_stable F f T y ((Nat.succ_le_succ (Finset.mem_Icc.mp hmem).2).trans hN)]
  have hc : ∀ j ∈ Finset.Icc 2 N, Continuous (frozenMode F f N T y j).uncurry :=
    fun j hj => h.continuous_frozenMode N T y (Finset.mem_Icc.mp hj).1
  rw [frozenProduct_eq_sum, testPair_sum hc hφ hδ, he, ← Finset.sum_sdiff_eq_sub hsub]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
    (fun j hmem => hb j (hj j hmem) φ hφ δ hδ s z)).trans ?_)
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (htail R hd).le) (by positivity)

theorem frozen_cauchy (hp : 1 < p) (hp' : p < 4 / 3) {ε : ℝ} (hε : 0 < ε) :
    ∃ J : ℕ, ∀ T y : ℝ, ∀ m ≥ J, ∀ n ≥ J,
      TestBound (frozenProduct F f n T y - frozenProduct F f m T y) (2 - 2 * p) ε := by
  obtain ⟨M, hM, _, hb⟩ := h.summable_frozen_bounds hp hp'
  obtain ⟨S, hS⟩ := summable_iff_vanishing_norm.mp hM (ε / 2) (half_pos hε)
  refine ⟨S.sup id + 1, ?_⟩
  intro T y m hm n hn φ hφ δ hδ s z
  rw [testPair_sub (h.continuous_frozenProduct n T y) (h.continuous_frozenProduct m T y) hφ hδ]
  have h₁ := h.frozen_tail hS T y hn (hb n T y) hφ hδ s z
  have h₂ := h.frozen_tail hS T y hm (hb m T y) hφ hδ s z
  rw [abs_sub_comm] at h₂
  exact (abs_sub_le _ _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

end RealBump
end GPAM
