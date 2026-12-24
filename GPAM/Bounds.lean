module

public import GPAM.TermBounds
public import Mathlib.Analysis.Normed.Group.InfiniteSum

/-!
# Uniform parabolic estimates for the driver and centered product

The dyadic majorant controls every truncation and every difference of two
truncations. These are the first estimate in §3 of `counterexample.tex`
and the corresponding estimate for the centered product `Z`.
-/

public section

namespace GPAM

variable {u : ℕ → ℝ → ℝ → ℝ} {M : ℕ → ℝ} {a ε : ℝ}

private theorem truncation_bound (hM : Summable M) (hm : ∀ j, 0 ≤ M j)
    (hu : ∀ j, 2 ≤ j → Continuous (u j).uncurry)
    (hb : ∀ j, 2 ≤ j → TestBound (u j) a (M j)) (N : ℕ) :
    TestBound (fun t x => ∑ j ∈ Finset.Icc 2 N, u j t x) a (1 + ∑' j, M j) := by
  refine (TestBound.sum (M := M) (fun j hj => hu j (Finset.mem_Icc.mp hj).1)
    (fun j hj => hb j (Finset.mem_Icc.mp hj).1)).mono ?_
  exact (hM.sum_le_tsum _ (fun j _ => hm j)).trans (le_add_of_nonneg_left zero_le_one)

private theorem truncation_tail {S : Finset ℕ}
    (htail : ∀ R : Finset ℕ, Disjoint R S → ‖∑ j ∈ R, M j‖ < ε)
    (hu : ∀ j, 2 ≤ j → Continuous (u j).uncurry)
    (hb : ∀ j, 2 ≤ j → TestBound (u j) a (M j))
    {m n : ℕ} (hm : S.sup id ≤ m) (hmn : m ≤ n) :
    TestBound ((fun t x => ∑ j ∈ Finset.Icc 2 n, u j t x) -
      (fun t x => ∑ j ∈ Finset.Icc 2 m, u j t x)) a ε := by
  let R := Finset.Icc 2 n \ Finset.Icc 2 m
  have hj : ∀ j ∈ R, 2 ≤ j := fun _ h => (Finset.mem_Icc.mp (Finset.mem_sdiff.mp h).1).1
  have hd : Disjoint R S := by
    refine Finset.disjoint_left.mpr fun j hr hs => (Finset.mem_sdiff.mp hr).2 ?_
    exact Finset.mem_Icc.mpr ⟨hj j hr, (Finset.le_sup (f := id) hs).trans hm⟩
  have he : (fun t x => ∑ j ∈ Finset.Icc 2 n, u j t x) -
      (fun t x => ∑ j ∈ Finset.Icc 2 m, u j t x) = fun t x => ∑ j ∈ R, u j t x := by
    funext t x
    exact (Finset.sum_sdiff_eq_sub (Finset.Icc_subset_Icc le_rfl hmn)).symm
  rw [he]
  refine (TestBound.sum (M := M) (fun j h => hu j (hj j h))
    (fun j h => hb j (hj j h))).mono ?_
  exact (le_abs_self _).trans (htail R hd).le

namespace RealBump

variable {F f c : ℝ → ℝ} (h : RealBump F f c) {p : ℝ}
include h

/-- Uniform in the terminal time, dyadic cutoff, base point, test and scale. -/
theorem truncation_bounds (hp : 1 < p) (hp' : p < 4 / 3) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T : ℝ) (N : ℕ),
      TestBound (truncNoise f N T) (-p) C ∧
      TestBound (truncZ F f c N T) (2 - 2 * p) C := by
  obtain ⟨M, hM, hm, hb⟩ := h.summable_term_bounds hp hp'
  refine ⟨1 + ∑' j, M j, add_pos_of_pos_of_nonneg zero_lt_one (tsum_nonneg hm), ?_⟩
  intro T N
  exact ⟨truncation_bound (u := noiseTerm f T) hM hm (fun _ hj =>
      (h.smooth_noiseTerm hj T).continuous) (fun j hj => (hb j hj T).1) N,
    truncation_bound (u := zTerm F f c T) hM hm (fun _ hj =>
      (h.smooth_zTerm hj T).continuous) (fun j hj => (hb j hj T).2) N⟩

/-- The two families are Cauchy in the same parabolic testing bounds. -/
theorem truncation_cauchy (hp : 1 < p) (hp' : p < 4 / 3) (hε : 0 < ε) :
    ∃ J : ℕ, ∀ T : ℝ, ∀ m ≥ J, ∀ n ≥ J,
      TestBound (truncNoise f n T - truncNoise f m T) (-p) ε ∧
      TestBound (truncZ F f c n T - truncZ F f c m T) (2 - 2 * p) ε := by
  obtain ⟨M, hM, _, hb⟩ := h.summable_term_bounds hp hp'
  obtain ⟨S, hS⟩ := summable_iff_vanishing_norm.mp hM ε hε
  refine ⟨S.sup id, ?_⟩
  intro T
  have htail {m n : ℕ} (hm : S.sup id ≤ m) (hmn : m ≤ n) :
      TestBound (truncNoise f n T - truncNoise f m T) (-p) ε ∧
      TestBound (truncZ F f c n T - truncZ F f c m T) (2 - 2 * p) ε :=
    ⟨truncation_tail (u := noiseTerm f T) hS (fun _ hj =>
        (h.smooth_noiseTerm hj T).continuous) (fun j hj => (hb j hj T).1) hm hmn,
      truncation_tail (u := zTerm F f c T) hS (fun _ hj =>
        (h.smooth_zTerm hj T).continuous) (fun j hj => (hb j hj T).2) hm hmn⟩
  intro m hm n hn
  rcases le_total m n with hmn | hnm
  · exact htail hm hmn
  · obtain ⟨h₁, h₂⟩ := htail hn hnm
    simpa only [neg_sub] using And.intro h₁.neg h₂.neg

end RealBump
end GPAM
