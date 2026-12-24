module

public import GPAM.HolderPotential

/-!
# Uniform parabolic Hölder estimates for the potential and its smooth perturbation

The estimates for `Wᴺ` are unconditional. To transfer them to a family `Qᴺ`
we bound the supremum and first partial derivatives of the remainder.
-/

public section

namespace GPAM

variable {F f c : ℝ → ℝ} {a p B ε : ℝ}

private theorem holder_tail {M : ℕ → ℝ} {S : Finset ℕ}
    (htail : ∀ R : Finset ℕ, Disjoint R S → ‖∑ j ∈ R, M j‖ < ε)
    (T : ℝ) (hb : ∀ j, 2 ≤ j → ParabolicHolder (potentialTerm F T j) a (M j))
    {m n : ℕ} (hm : S.sup id ≤ m) (hmn : m ≤ n) :
    ParabolicHolder (truncPotential F n T - truncPotential F m T) a ε := by
  let R := Finset.Icc 2 n \ Finset.Icc 2 m
  have hj : ∀ j ∈ R, 2 ≤ j := fun _ h => (Finset.mem_Icc.mp (Finset.mem_sdiff.mp h).1).1
  have hd : Disjoint R S := by
    refine Finset.disjoint_left.mpr fun j hr hs => (Finset.mem_sdiff.mp hr).2 ?_
    exact Finset.mem_Icc.mpr ⟨hj j hr, (Finset.le_sup (f := id) hs).trans hm⟩
  have he : truncPotential F n T - truncPotential F m T =
      fun t x => ∑ j ∈ R, potentialTerm F T j t x := by
    funext t x
    exact (Finset.sum_sdiff_eq_sub (Finset.Icc_subset_Icc le_rfl hmn)).symm
  rw [he]
  refine (ParabolicHolder.sum (M := M) (fun j h => hb j (hj j h))).mono ?_
  exact (le_abs_self _).trans (htail R hd).le

namespace RealBump

variable (h : RealBump F f c)
include h

theorem holder_truncPotential (hp : 1 < p) (hp' : p < 4 / 3) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T : ℝ) (N : ℕ), ParabolicHolder (truncPotential F N T) (2 - p) C := by
  obtain ⟨M, hM, hm, hb⟩ := h.summable_potential_holder hp hp'
  refine ⟨1 + ∑' j, M j, add_pos_of_pos_of_nonneg zero_lt_one (tsum_nonneg hm), ?_⟩
  intro T N
  refine (ParabolicHolder.sum (S := Finset.Icc 2 N) (M := M)
    (fun j hj => hb j (Finset.mem_Icc.mp hj).1 T)).mono ?_
  exact (hM.sum_le_tsum _ (fun j _ => hm j)).trans (le_add_of_nonneg_left zero_le_one)

theorem holder_truncPotential_cauchy (hp : 1 < p) (hp' : p < 4 / 3) (hε : 0 < ε) :
    ∃ J : ℕ, ∀ T : ℝ, ∀ m ≥ J, ∀ n ≥ J,
      ParabolicHolder (truncPotential F n T - truncPotential F m T) (2 - p) ε := by
  obtain ⟨M, hM, _, hb⟩ := h.summable_potential_holder hp hp'
  obtain ⟨S, hS⟩ := summable_iff_vanishing_norm.mp hM ε hε
  refine ⟨S.sup id, ?_⟩
  intro T m hm n hn
  have hu := fun j hj => hb j hj T
  rcases le_total m n with hmn | hnm
  · exact holder_tail hS T hu hm hmn
  · simpa only [neg_sub] using (holder_tail hS T hu hn hnm).neg

theorem holder_Q (hp : 1 < p) (hp' : p < 4 / 3) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T : ℝ) (N : ℕ) (Q : ℝ → ℝ → ℝ),
      DerivativeBound (Q - truncPotential F N T) B →
      (∀ t x, |Q t x - truncPotential F N T t x| ≤ B) →
      ParabolicHolder Q (2 - p) C := by
  obtain ⟨A, hA, ha⟩ := h.holder_truncPotential hp hp'
  refine ⟨2 * B + A, by positivity, ?_⟩
  intro T N Q hd hb
  have hY := hd.holder (a := 2 - p) (by linarith) (by linarith) hB.le hb
  simpa only [sub_add_cancel] using hY.add (ha T N)

/-- The difference estimate lets one use any uniformly Cauchy control of the
remainder and its derivatives, with no cutoff dependence in the tolerance. -/
theorem holder_Q_tail (hp : 1 < p) (hp' : p < 4 / 3) (hε : 0 < ε) :
    ∃ J : ℕ, ∀ T : ℝ, ∀ m ≥ J, ∀ n ≥ J, ∀ Q R : ℝ → ℝ → ℝ,
      let Y := (Q - truncPotential F n T) - (R - truncPotential F m T)
      DerivativeBound Y (ε / 4) → (∀ t x, |Y t x| ≤ ε / 4) →
        ParabolicHolder (Q - R) (2 - p) ε := by
  obtain ⟨J, hJ⟩ := h.holder_truncPotential_cauchy hp hp' (half_pos hε)
  refine ⟨J, ?_⟩
  intro T m hm n hn Q R Y hd hb
  have hY := hd.holder (a := 2 - p) (by linarith) (by linarith) (by positivity) hb
  have he : Y + (truncPotential F n T - truncPotential F m T) = Q - R := by
    unfold Y
    abel
  rw [← he]
  exact (hY.add (hJ T m hm n hn)).mono (by linarith)

theorem holder_Q_cauchy {Q : ℕ → ℝ → ℝ → ℝ} {T : ℝ}
    (hp : 1 < p) (hp' : p < 4 / 3)
    (hc : ∀ η : ℝ, 0 < η → ∃ J : ℕ, ∀ m ≥ J, ∀ n ≥ J,
      let Y := (Q n - truncPotential F n T) - (Q m - truncPotential F m T)
      DerivativeBound Y η ∧ ∀ t x, |Y t x| ≤ η)
    (hε : 0 < ε) :
    ∃ J : ℕ, ∀ m ≥ J, ∀ n ≥ J, ParabolicHolder (Q n - Q m) (2 - p) ε := by
  obtain ⟨I, hi⟩ := h.holder_Q_tail hp hp' hε
  obtain ⟨J, hj⟩ := hc (ε / 4) (by positivity)
  refine ⟨max I J, ?_⟩
  intro m hm n hn
  obtain ⟨hmI, hmJ⟩ := max_le_iff.mp hm
  obtain ⟨hnI, hnJ⟩ := max_le_iff.mp hn
  obtain ⟨hd, hb⟩ := hj m hmJ n hnJ
  exact hi T m hmI n hnI (Q n) (Q m) hd hb

end RealBump
end GPAM
