module

public import GPAM.RegradingLimits
public import Mathlib.Topology.Sequences
-- Unfold the predicate JetsConverge in the moving-point argument.
import all GPAM.RegradingLimits
import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
# Uniform convergence of the changes of grading on compact sets

A convergent subsequence of moving base points reduces uniform estimates
to the fixed-limit jet calculation. Each input jet coefficient can have
its own convergence rate. The resulting cutoff estimate has a single rate
for every base point of the compact set and every matrix entry in both
directions.
-/

public section

open Filter Topology

namespace GPAM.Symbols.Regrading

open Forest

variable {X : Type*} [TopologicalSpace X]

/-- Uniform convergence of the old polynomial jets on `S` to continuous
coefficients. The only input coordinates used are those below the old
integration cutoff. -/
structure JetsConvergeOn (p : ℝ) (K : ℕ → X → Forest → Series) (J : X → Forest → Series)
    (S : Set X) : Prop where
  continuous : ∀ a b : Forest, b.counts.2 = 0 →
    (b.counts.1 : ℝ) < degree p (integrate a) →
    ContinuousOn (fun z ↦ (J z a).coeff b) S
  uniform : ∀ a b : Forest, b.counts.2 = 0 →
    (b.counts.1 : ℝ) < degree p (integrate a) →
    TendstoUniformlyOn (fun n z ↦ (K n z a).coeff b) (fun z ↦ (J z a).coeff b) atTop S

namespace JetsConvergeOn

variable {K : ℕ → X → Forest → Series} {J : X → Forest → Series} {S : Set X}
  {p β : ℝ} (h : JetsConvergeOn p K J S)
include h

/-- Approximating and limiting jets at a moving base point both converge
to the same jet. -/
theorem along {z : ℕ → X} {x : X} {n : ℕ → ℕ} (hx : x ∈ S)
    (hz : Tendsto z atTop (𝓝[S] x)) (hn : Tendsto n atTop atTop) :
    JetsConverge p (fun m ↦ K (n m) (z m)) (J x) ∧
    JetsConverge p (fun m ↦ J (z m)) (J x) := by
  constructor
  · intro a b hb hd
    exact ((h.uniform a b hb hd).seq_tendstoUniformlyOn n hn).tendsto_comp
      (h.continuous a b hb hd x hx) hz
  · intro a b hb hd
    exact (h.continuous a b hb hd x hx).tendsto.comp hz

variable [FirstCountableTopology X]

/-- If an estimate eventually holds for jets converging to the same limit,
it holds uniformly on compact sets of base points. -/
theorem uniform_of_common_limit (hS : IsCompact S)
    {P : (Forest → Series) → (Forest → Series) → Prop}
    (hP : ∀ {U V : ℕ → Forest → Series} {W : Forest → Series},
      JetsConverge p U W → JetsConverge p V W → ∀ᶠ m in atTop, P (U m) (V m)) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ z ∈ S, P (K n z) (J z) := by
  by_contra! bad
  choose n hn z hz hbad using bad
  obtain ⟨x, hx, r, hr, hxr⟩ := hS.tendsto_subseq hz
  have hzr : Tendsto (z ∘ r) atTop (𝓝[S] x) :=
    tendsto_nhdsWithin_iff.mpr ⟨hxr, Eventually.of_forall fun m ↦ hz (r m)⟩
  have hn' : Tendsto n atTop atTop := tendsto_atTop_mono hn tendsto_id
  obtain ⟨h₁, h₂⟩ := h.along hx hzr (hn'.comp hr.tendsto_atTop)
  obtain ⟨m, hm⟩ := (hP h₁ h₂).exists
  exact hbad (r m) hm

omit h [FirstCountableTopology X] in
private theorem half_triangle {a b c ε : ℝ} (ha : |a - c| < ε / 2)
    (hb : |b - c| < ε / 2) : |a - b| < ε := by
  rw [abs_sub_comm b c] at hb
  exact (abs_sub_le a c b).trans_lt ((add_lt_add ha hb).trans_eq (add_halves ε))

/-- Uniform convergence at a finite cutoff on a compact set of base
points. The output symbol is unrestricted, and the same threshold applies
to the inverse matrices. -/
theorem uniform_cutoff (hS : IsCompact S) (hp : p ≤ β) (hβ : β < 2)
    (D : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ z ∈ S, ∀ a : Forest, degree β a ≤ D → ∀ b : Forest,
      |(regrade p β (K n z) (basis a)).coeff b - (regrade p β (J z) (basis a)).coeff b| < ε ∧
      |((equivalence hp hβ (K n z)).symm (basis a)).coeff b -
        ((equivalence hp hβ (J z)).symm (basis a)).coeff b| < ε := by
  apply h.uniform_of_common_limit hS (P := fun U V ↦
    ∀ a : Forest, degree β a ≤ D → ∀ b : Forest,
      |(regrade p β U (basis a)).coeff b - (regrade p β V (basis a)).coeff b| < ε ∧
      |((equivalence hp hβ U).symm (basis a)).coeff b -
        ((equivalence hp hβ V).symm (basis a)).coeff b| < ε)
  intro U V W hU hV
  filter_upwards [eventually_atTop.mpr (hU.uniform_cutoff hp hβ D (half_pos hε)),
    eventually_atTop.mpr (hV.uniform_cutoff hp hβ D (half_pos hε))] with n hu hv a ha b
  exact ⟨half_triangle (hu a ha b).1 (hv a ha b).1, half_triangle (hu a ha b).2 (hv a ha b).2⟩

/-- The transformed Taylor jets converge uniformly as well. The bound on
the input forest is in the new grading, with no restriction on the output. -/
theorem uniform_newJet (hS : IsCompact S) (hβ : β < 2)
    (D : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ z ∈ S, ∀ a : Forest, degree β a ≤ D → ∀ b : Forest,
      |(newJet p β (K n z) (basis a)).coeff b - (newJet p β (J z) (basis a)).coeff b| < ε := by
  apply h.uniform_of_common_limit hS (P := fun U V ↦
    ∀ a : Forest, degree β a ≤ D → ∀ b : Forest,
      |(newJet p β U (basis a)).coeff b - (newJet p β V (basis a)).coeff b| < ε)
  intro U V W hU hV
  apply (eventually_all_finite (finite_degree_le hβ D)).mpr
  intro a _
  have ha := FiniteLimit.const (basis a)
  filter_upwards [(hU.newJet_limit β ha).uniform_coeff (half_pos hε),
    (hV.newJet_limit β ha).uniform_coeff (half_pos hε)] with n hu hv b
  exact half_triangle (hu b) (hv b)

end JetsConvergeOn
end GPAM.Symbols.Regrading
