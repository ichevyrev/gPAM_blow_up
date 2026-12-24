module

public import GPAM.Regrading
public import Mathlib.Topology.Algebra.Ring.Real

/-!
# Coefficientwise convergence of the changes of grading

Fix the gradings and the base point of Remark 4.4. Only convergence of the
old Taylor coefficients strictly below the old cutoff is needed. The proof
also produces a common finite set of possible output symbols for each input.
-/

public section

open Filter Topology

namespace GPAM.Symbols.Regrading

open Forest

/-- Coefficientwise convergence inside a single finite coordinate subspace. -/
def FiniteLimit (v : ℕ → Series) (w : Series) : Prop :=
  (∃ s : Finset Forest, w.coeff.support ⊆ s ∧ ∀ n, (v n).coeff.support ⊆ s) ∧
  ∀ a : Forest, Tendsto (fun n ↦ (v n).coeff a) atTop (𝓝 (w.coeff a))

namespace FiniteLimit

variable {v u : ℕ → Series} {w z : Series}

theorem const (w : Series) : FiniteLimit (fun _ ↦ w) w :=
  ⟨⟨w.coeff.support, Finset.Subset.refl _, fun _ ↦ Finset.Subset.refl _⟩,
    fun _ ↦ tendsto_const_nhds⟩

theorem add (h : FiniteLimit v w) (g : FiniteLimit u z) :
    FiniteLimit (fun n ↦ v n + u n) (w + z) := by
  classical
  obtain ⟨s, hs, hs'⟩ := h.1
  obtain ⟨t, ht, ht'⟩ := g.1
  refine ⟨⟨s ∪ t, ?_, fun n ↦ ?_⟩, fun a ↦ (h.2 a).add (g.2 a)⟩
  · exact Finsupp.support_add.trans (Finset.union_subset_union hs ht)
  · exact Finsupp.support_add.trans (Finset.union_subset_union (hs' n) (ht' n))

theorem sub (h : FiniteLimit v w) (g : FiniteLimit u z) :
    FiniteLimit (fun n ↦ v n - u n) (w - z) := by
  classical
  obtain ⟨s, hs, hs'⟩ := h.1
  obtain ⟨t, ht, ht'⟩ := g.1
  refine ⟨⟨s ∪ t, ?_, fun n ↦ ?_⟩, fun a ↦ (h.2 a).sub (g.2 a)⟩
  · exact Finsupp.support_sub.trans (Finset.union_subset_union hs ht)
  · exact Finsupp.support_sub.trans (Finset.union_subset_union (hs' n) (ht' n))

theorem smul {r : ℕ → ℝ} {a : ℝ} (h : FiniteLimit v w) (hr : Tendsto r atTop (𝓝 a)) :
    FiniteLimit (fun n ↦ r n • v n) (a • w) := by
  obtain ⟨s, hs, hs'⟩ := h.1
  exact ⟨⟨s, Finsupp.support_smul.trans hs, fun n ↦ Finsupp.support_smul.trans (hs' n)⟩,
    fun b ↦ hr.mul (h.2 b)⟩

theorem sum {ι : Type*} (s : Finset ι) {x : ℕ → ι → Series} {y : ι → Series}
    (h : ∀ i ∈ s, FiniteLimit (fun n ↦ x n i) (y i)) :
    FiniteLimit (fun n ↦ ∑ i ∈ s, x n i) (∑ i ∈ s, y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using const (0 : Series)
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private theorem expand (L : Series →ₗ[ℝ] Series) {s : Finset Forest} (hs : w.coeff.support ⊆ s) :
    L w = ∑ a ∈ s, w.coeff a • L (basis a) := by
  have hw : w = ∑ a ∈ w.coeff.support, w.coeff a • basis a := by
    simpa only [Finsupp.sum, basis, MonoidAlgebra.of_apply, MonoidAlgebra.smul_single,
      smul_eq_mul, mul_one] using (MonoidAlgebra.sum_coeff_single w).symm
  calc
    _ = L (∑ a ∈ w.coeff.support, w.coeff a • basis a) := congrArg L hw
    _ = _ := by
      rw [map_sum]
      simp_rw [map_smul]
      exact Finset.sum_subset hs fun a _ ha ↦ by rw [Finsupp.notMem_support_iff.mp ha, zero_smul]

theorem linear (h : FiniteLimit v w) (L : ℕ → Series →ₗ[ℝ] Series)
    (A : Series →ₗ[ℝ] Series) (hL : ∀ a, FiniteLimit (fun n ↦ L n (basis a)) (A (basis a))) :
    FiniteLimit (fun n ↦ L n (v n)) (A w) := by
  obtain ⟨s, hs, hs'⟩ := h.1
  rw [expand A hs, funext fun n ↦ expand (L n) (hs' n)]
  exact sum s fun a _ ↦ (hL a).smul (h.2 a)

theorem mul (h : FiniteLimit v w) (g : FiniteLimit u z) :
    FiniteLimit (fun n ↦ v n * u n) (w * z) := by
  refine h.linear (fun n ↦ LinearMap.mulRight ℝ (u n)) (LinearMap.mulRight ℝ z) ?_
  intro a
  exact g.linear (fun _ ↦ LinearMap.mulLeft ℝ (basis a)) (LinearMap.mulLeft ℝ (basis a))
    (fun _ ↦ const _)

theorem jet {D : ℝ}
    (h : ∀ b : Forest, b.counts.2 = 0 → (b.counts.1 : ℝ) < D →
      Tendsto (fun n ↦ (v n).coeff b) atTop (𝓝 (w.coeff b))) :
    FiniteLimit (fun n ↦ jetBelow D (v n)) (jetBelow D w) := by
  have hf := finite_degree_le (show (1 : ℝ) < 2 by norm_num) D
  have hs (x : Series) : (jetBelow D x).coeff.support ⊆ hf.toFinset := by
    intro b hb
    obtain ⟨_, hb₀, hb'⟩ := mem_jetBelow.mp hb
    apply hf.mem_toFinset.mpr
    change degree 1 b ≤ D
    simpa only [degree, hb₀, Nat.cast_zero, zero_mul, add_zero] using hb'.le
  refine ⟨⟨hf.toFinset, hs _, fun n ↦ hs _⟩, ?_⟩
  intro b
  simp only [jetBelow, MonoidAlgebra.coeff_ofCoeff, Finsupp.filter_apply]
  by_cases hb : b.counts.2 = 0 ∧ (b.counts.1 : ℝ) < D
  · simp only [hb]
    exact h b hb.1 hb.2
  · simp only [hb, ite_false]
    exact tendsto_const_nhds

/-- The common finite support upgrades coordinatewise convergence to a
uniform estimate over all output coordinates. -/
theorem uniform_coeff (h : FiniteLimit v w) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ b : Forest, |(v n).coeff b - w.coeff b| < ε := by
  obtain ⟨s, hs, hs'⟩ := h.1
  have hev : ∀ᶠ n in atTop, ∀ b ∈ s, |(v n).coeff b - w.coeff b| < ε := by
    rw [eventually_all_finset]
    intro b _
    simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp (h.2 b) ε hε
  filter_upwards [hev] with n hn b
  by_cases hb : b ∈ s
  · exact hn b hb
  rw [Finsupp.notMem_support_iff.mp (fun h ↦ hb (hs' n h)),
    Finsupp.notMem_support_iff.mp (fun h ↦ hb (hs h)), sub_zero, abs_zero]
  exact hε

end FiniteLimit

variable {p β : ℝ} {J : Forest → Series} {K : ℕ → Forest → Series}

/-- Only actual old-jet coefficients are required to converge. -/
def JetsConverge (p : ℝ) (K : ℕ → Forest → Series) (J : Forest → Series) : Prop :=
  ∀ a b : Forest, b.counts.2 = 0 → (b.counts.1 : ℝ) < degree p (integrate a) →
    Tendsto (fun n ↦ (K n a).coeff b) atTop (𝓝 ((J a).coeff b))

namespace JetsConverge

variable (h : JetsConverge p K J)
include h

theorem oldJet_limit {v : ℕ → Series} {w : Series} (hv : FiniteLimit v w) :
    FiniteLimit (fun n ↦ oldJet p (K n) (v n)) (oldJet p J w) := by
  refine hv.linear (fun n ↦ oldJet p (K n)) (oldJet p J) ?_
  intro a
  simp only [oldJet, extend_basis]
  exact FiniteLimit.jet (h a)

theorem basis_limit (β : ℝ) (a : Forest) :
    FiniteLimit (fun n ↦ regrade p β (K n) (basis a)) (regrade p β J (basis a)) := by
  induction a using Forest.induction_on with
  | unit => simp only [map_one]; exact FiniteLimit.const _
  | time => simp only [regrade_time]; exact FiniteLimit.const _
  | space => simp only [regrade_space]; exact FiniteLimit.const _
  | mul a b ha hb =>
    simp only [map_mul]
    exact ha.mul hb
  | tree a ha =>
    simp only [regrade_integrate, restored]
    have hj := h.oldJet_limit ha
    exact (ha.linear (fun _ ↦ graft) graft (fun _ ↦ FiniteLimit.const _)).add
      (hj.sub (FiniteLimit.jet (fun b _ _ ↦ hj.2 b)))

theorem regrade_limit (β : ℝ) {v : ℕ → Series} {w : Series} (hv : FiniteLimit v w) :
    FiniteLimit (fun n ↦ regrade p β (K n) (v n)) (regrade p β J w) :=
  hv.linear (fun n ↦ (regrade p β (K n)).toLinearMap) (regrade p β J).toLinearMap
    (h.basis_limit β)

theorem newJet_limit (β : ℝ) {v : ℕ → Series} {w : Series} (hv : FiniteLimit v w) :
    FiniteLimit (fun n ↦ newJet p β (K n) (v n)) (newJet p β J w) := by
  refine hv.linear (fun n ↦ newJet p β (K n)) (newJet p β J) ?_
  intro a
  simp only [newJet, extend_basis]
  exact FiniteLimit.jet fun b _ _ ↦ (h.oldJet_limit (h.basis_limit β a)).2 b

omit h in
private theorem inverse_step (hp : p ≤ β) (hβ : β < 2) (J : Forest → Series) (v : Series) :
    (equivalence hp hβ J).symm v = v - (equivalence hp hβ J).symm (error p β J v) := by
  rw [error_apply, map_sub]
  have he : (equivalence hp hβ J).symm (regrade p β J v) = v :=
    (equivalence hp hβ J).symm_apply_apply _
  rw [he, sub_sub_cancel]

/-- Inverse matrices converge by the same finite recursion as inversion itself. -/
theorem inverse_limit (hp : p ≤ β) (hβ : β < 2) {v : ℕ → Series} {w : Series}
    (hv : FiniteLimit v w) :
    FiniteLimit (fun n ↦ (equivalence hp hβ (K n)).symm (v n)) ((equivalence hp hβ J).symm w) := by
  obtain ⟨s, hs, hs'⟩ := hv.1
  let d := s.sup (fun a ↦ a.counts.2) + 1
  have hlt : ∀ a ∈ s, a.counts.2 < d := fun a ha ↦
    Nat.lt_succ_of_le (Finset.le_sup (f := fun a ↦ a.counts.2) ha)
  have hw : ∀ a ∈ w.coeff.support, a.counts.2 < d := fun a ha ↦ hlt a (hs ha)
  have hn : ∀ n, ∀ a ∈ (v n).coeff.support, a.counts.2 < d :=
    fun n a ha ↦ hlt a (hs' n ha)
  clear hs hs' hlt
  clear_value d
  induction d generalizing v w with
  | zero =>
    rw [zero_of_bound hw, funext fun n ↦ zero_of_bound (hn n)]
    simp only [map_zero]
    exact FiniteLimit.const _
  | succ d ih =>
    have he : FiniteLimit (fun n ↦ error p β (K n) (v n)) (error p β J w) :=
      (h.regrade_limit β hv).sub hv
    rw [inverse_step hp hβ J w, funext fun n ↦ inverse_step hp hβ (K n) (v n)]
    exact hv.sub (ih he (error_lowers hp hβ J hw) (fun n ↦ error_lowers hp hβ (K n) (hn n)))

/-- At any finite cutoff a single threshold suffices for all matrix entries
of both changes of basis. No cutoff on the output index is needed. -/
theorem uniform_cutoff (hp : p ≤ β) (hβ : β < 2) (D : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ a : Forest, degree β a ≤ D → ∀ b : Forest,
      |(regrade p β (K n) (basis a)).coeff b - (regrade p β J (basis a)).coeff b| < ε ∧
      |((equivalence hp hβ (K n)).symm (basis a)).coeff b -
        ((equivalence hp hβ J).symm (basis a)).coeff b| < ε := by
  apply eventually_atTop.mp
  apply (eventually_all_finite (finite_degree_le hβ D)).mpr
  intro a _
  filter_upwards [(h.basis_limit β a).uniform_coeff hε,
    (h.inverse_limit hp hβ (FiniteLimit.const (basis a))).uniform_coeff hε] with n hn hn' b
  exact ⟨hn b, hn' b⟩

end JetsConverge
end GPAM.Symbols.Regrading
