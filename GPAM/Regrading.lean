module

public import GPAM.Symbols
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.MonoidAlgebra.Support
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Changing the noise homogeneity

This is the algebraic change of basis in Remark 4.4 of `counterexample.tex`
at a fixed base point. Both families use the same coefficient space. In
family B, the basis vector indexed by `a` denotes `a Ξ`, so that adjoining
the terminal noise leaves the coefficient array unchanged.

The old Taylor coefficients can be arbitrary. The strict degree cutoffs
and restriction to polynomials are built into the jet operators below.
-/

@[expose] public section
noncomputable section

open scoped Pointwise

namespace GPAM.Symbols.Regrading

open Forest

/-- Finite real linear combinations of forests. -/
abbrev Series := MonoidAlgebra ℝ Forest

/-- A single forest with coefficient one. -/
def basis : Forest →* Series := MonoidAlgebra.of ℝ Forest

/-- Extend values on basis vectors by linearity. -/
def extend (v : Forest → Series) : Series →ₗ[ℝ] Series :=
  (Finsupp.linearCombination ℝ v).comp (MonoidAlgebra.coeffLinearEquiv ℝ).toLinearMap

@[simp] theorem extend_basis (v : Forest → Series) (a : Forest) :
    extend v (basis a) = v a := by
  change Finsupp.linearCombination ℝ v (Finsupp.single a 1) = _
  rw [Finsupp.linearCombination_single, one_smul]

/-- Linear integration from family B to family A. -/
def graft : Series →ₗ[ℝ] Series := extend (fun a ↦ basis (integrate a))

@[simp] theorem graft_basis (a : Forest) : graft (basis a) = basis (integrate a) :=
  extend_basis _ _

/-- Projection to polynomials of parabolic degree strictly below `D`. -/
def jetBelow (D : ℝ) (v : Series) : Series :=
  .ofCoeff (v.coeff.filter fun b ↦ b.counts.2 = 0 ∧ (b.counts.1 : ℝ) < D)

/-- The old jet applied separately to each input component. -/
def oldJet (p : ℝ) (J : Forest → Series) : Series →ₗ[ℝ] Series :=
  extend fun a ↦ jetBelow (degree p (integrate a)) (J a)

/-- The polynomial part restored when the new cutoff is `D`. -/
def restored (p D : ℝ) (J : Forest → Series) (v : Series) : Series :=
  oldJet p J v - jetBelow D (oldJet p J v)

variable (p β : ℝ) (J : Forest → Series)

/-- Change of grading on a binary presentation of the forest. -/
def rawMap : Raw → Series
  | .unit => 1
  | .time => basis time
  | .space => basis space
  | .mul a b => rawMap a * rawMap b
  | .integrate a =>
    graft (rawMap a) + restored p (degree β (integrate ⟦a⟧)) J (rawMap a)

theorem rawMap_congr {a b : Raw} (h : Raw.Rel a b) : rawMap p β J a = rawMap p β J b := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
  | mul _ _ ih ih' => rw [rawMap, rawMap, ih, ih']
  | @integrate a b h ih =>
    have he : (⟦a⟧ : Forest) = ⟦b⟧ := Quotient.sound h
    rw [rawMap, rawMap, he, ih]
  | assoc => exact mul_assoc _ _ _
  | comm => exact mul_comm _ _
  | unit_mul => exact one_mul _

/-- The transformation on unordered forests is multiplicative. -/
def forestMap : Forest →* Series where
  toFun := Quotient.lift (rawMap p β J) (fun _ _ h ↦ rawMap_congr p β J h)
  map_one' := rfl
  map_mul' a b := Quotient.inductionOn₂ a b fun _ _ ↦ rfl

/-- The linear multiplicative map `M_z` on both coefficient spaces. -/
def regrade : Series →ₐ[ℝ] Series := MonoidAlgebra.lift ℝ Series Forest (forestMap p β J)

theorem regrade_basis (a : Forest) : regrade p β J (basis a) = forestMap p β J a :=
  MonoidAlgebra.lift_of (forestMap p β J) a

@[simp] theorem regrade_time : regrade p β J (basis time) = basis time := by
  rw [regrade_basis]
  rfl

@[simp] theorem regrade_space : regrade p β J (basis space) = basis space := by
  rw [regrade_basis]
  rfl

theorem regrade_integrate (a : Forest) :
    regrade p β J (basis (integrate a)) = graft (regrade p β J (basis a)) +
      restored p (degree β (integrate a)) J (regrade p β J (basis a)) := by
  rw [regrade_basis, regrade_basis]
  exact Quotient.inductionOn a fun _ ↦ rfl

/-- Formula (change) with the new jet defined by strict projection of the old one. -/
theorem change_formula (a : Forest) :
    regrade p β J (basis (integrate a)) =
      graft (regrade p β J (basis a)) + oldJet p J (regrade p β J (basis a)) -
      jetBelow (degree β (integrate a)) (oldJet p J (regrade p β J (basis a))) := by
  rw [regrade_integrate, restored, add_sub_assoc]

variable {p β J}

private theorem mem_basis {a b : Forest} (h : b ∈ (basis a).coeff.support) : b = a := by
  classical
  change b ∈ (Finsupp.single a (1 : ℝ)).support at h
  exact Finset.mem_singleton.mp (Finsupp.support_single_subset h)

private theorem mem_sum {v w : Series} {b : Forest} (h : b ∈ (v + w).coeff.support) :
    b ∈ v.coeff.support ∨ b ∈ w.coeff.support := by
  classical
  exact Finset.mem_union.mp (Finsupp.support_add h)

private theorem mem_prod {v w : Series} {b : Forest} (h : b ∈ (v * w).coeff.support) :
    ∃ c ∈ v.coeff.support, ∃ d ∈ w.coeff.support, c * d = b := by
  classical
  exact Finset.mem_mul.mp (MonoidAlgebra.support_coeff_mul_subset v w h)

private theorem mem_image {v : Series} {b : Forest} (L : Series →ₗ[ℝ] Series)
    (h : b ∈ (L v).coeff.support) :
    ∃ a ∈ v.coeff.support, b ∈ (L (basis a)).coeff.support := by
  have hv : v = ∑ a ∈ v.coeff.support, v.coeff a • basis a := by
    simpa only [Finsupp.sum, basis, MonoidAlgebra.of_apply, MonoidAlgebra.smul_single,
      smul_eq_mul, mul_one] using (MonoidAlgebra.sum_coeff_single v).symm
  rw [hv, map_sum, Finsupp.mem_support_iff, MonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply] at h
  obtain ⟨a, ha, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [map_smul, MonoidAlgebra.coeff_smul] at hne
  exact ⟨a, ha, Finsupp.support_smul (Finsupp.mem_support_iff.mpr hne)⟩

theorem mem_jetBelow {D : ℝ} {v : Series} {b : Forest} :
    b ∈ (jetBelow D v).coeff.support ↔
      b ∈ v.coeff.support ∧ b.counts.2 = 0 ∧ (b.counts.1 : ℝ) < D := by
  rw [jetBelow, MonoidAlgebra.coeff_ofCoeff, Finsupp.support_filter, Finset.mem_filter]

theorem mem_oldJet {v : Series} {b : Forest} (h : b ∈ (oldJet p J v).coeff.support) :
    b.counts.2 = 0 ∧ ∃ a ∈ v.coeff.support, (b.counts.1 : ℝ) < degree p (integrate a) := by
  obtain ⟨a, ha, hb⟩ := mem_image (oldJet p J) h
  rw [oldJet, extend_basis, mem_jetBelow] at hb
  exact ⟨hb.2.1, a, ha, hb.2.2⟩

/-- In particular, terms at equality with the new cutoff are restored. -/
theorem mem_restored {D : ℝ} {v : Series} {b : Forest} :
    b ∈ (restored p D J v).coeff.support ↔
      b ∈ (oldJet p J v).coeff.support ∧ D ≤ (b.counts.1 : ℝ) := by
  rw [restored, MonoidAlgebra.coeff_sub, jetBelow, MonoidAlgebra.coeff_ofCoeff,
    Finsupp.mem_support_iff, Finsupp.sub_apply, Finsupp.filter_apply]
  by_cases hb : b ∈ (oldJet p J v).coeff.support
  · have hpol := (mem_oldJet hb).1
    have hn := Finsupp.mem_support_iff.mp hb
    by_cases hlt : (b.counts.1 : ℝ) < D
    · simp [hpol, hlt, hlt.not_ge]
    · simp [hlt, le_of_not_gt hlt, hn, hb]
  · have hz := not_ne_iff.mp (mt Finsupp.mem_support_iff.mpr hb)
    simp [hz, hb]

private theorem mem_graft {v : Series} {b : Forest} (h : b ∈ (graft v).coeff.support) :
    ∃ a ∈ v.coeff.support, integrate a = b := by
  obtain ⟨a, ha, hb⟩ := mem_image graft h
  rw [graft_basis] at hb
  exact ⟨a, ha, (mem_basis hb).symm⟩

private theorem weak_comparison (hp : p ≤ β) {a b : Forest}
    (h : ∀ c ∈ (regrade p β J (basis a) - basis a).coeff.support,
      c.counts.2 < a.counts.2 ∧ 0 < c.counts.1 ∧ degree β a ≤ degree p c)
    (hb : b ∈ (regrade p β J (basis a)).coeff.support) :
    b.counts.2 ≤ a.counts.2 ∧ degree β a ≤ degree p b := by
  rw [← sub_add_cancel (regrade p β J (basis a)) (basis a)] at hb
  rcases mem_sum hb with he | he
  · exact ⟨(h b he).1.le, (h b he).2.2⟩
  · rw [mem_basis he]
    exact ⟨le_rfl, degree_mono_noise hp a⟩

/-- The change is triangular in the number of integrations. Every newly
created term also has a polynomial factor somewhere in its tree, and its
old degree dominates the new degree of the input. -/
theorem error_support (hp : p ≤ β) (hβ : β < 2) (J : Forest → Series) (a : Forest) :
    ∀ b ∈ (regrade p β J (basis a) - basis a).coeff.support,
      b.counts.2 < a.counts.2 ∧ 0 < b.counts.1 ∧ degree β a ≤ degree p b := by
  induction a using Forest.induction_on with
  | unit => simp
  | time => simp
  | space => simp
  | mul a b ha hb =>
    intro c hc
    rw [map_mul, map_mul, show regrade p β J (basis a) * regrade p β J (basis b) -
        basis a * basis b =
        (regrade p β J (basis a) - basis a) * regrade p β J (basis b) +
        basis a * (regrade p β J (basis b) - basis b) by
      rw [sub_mul, mul_sub]; abel] at hc
    rcases mem_sum hc with hc | hc
    · obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod hc
      obtain ⟨h₁, h₂, h₃⟩ := ha x hx
      obtain ⟨h₄, h₅⟩ := weak_comparison hp hb hy
      simp only [counts_mul, Prod.fst_add, Prod.snd_add, degree_mul]
      exact ⟨Nat.add_lt_add_of_lt_of_le h₁ h₄, Nat.add_pos_left h₂ _, add_le_add h₃ h₅⟩
    · obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod hc
      obtain ⟨h₁, h₂, h₃⟩ := hb y hy
      rw [mem_basis hx]
      simp only [counts_mul, Prod.fst_add, Prod.snd_add, degree_mul]
      exact ⟨Nat.add_lt_add_left h₁ _, Nat.add_pos_right _ h₂,
        add_le_add (degree_mono_noise hp a) h₃⟩
  | tree a ha =>
    intro b hb
    rw [regrade_integrate, add_sub_right_comm, ← graft_basis, ← map_sub] at hb
    rcases mem_sum hb with hb | hb
    · obtain ⟨x, hx, rfl⟩ := mem_graft hb
      obtain ⟨h₁, h₂, h₃⟩ := ha x hx
      simp only [counts_integrate, Prod.fst_add, Prod.snd_add, add_zero, degree_integrate]
      exact ⟨Nat.succ_lt_succ h₁, h₂, add_le_add h₃ (sub_le_sub_left hp _)⟩
    · obtain ⟨hj, hdeg⟩ := mem_restored.mp hb
      have hpol := (mem_oldJet hj).1
      have hd : 0 < degree β (integrate a) := by
        rw [degree_integrate]
        exact add_pos_of_nonneg_of_pos (degree_nonneg hβ _) (sub_pos.mpr hβ)
      refine ⟨by simp [hpol], Nat.cast_pos.mp (hd.trans_le hdeg), ?_⟩
      simpa only [degree, hpol, Nat.cast_zero, zero_mul, add_zero] using hdeg

/-- Comparison for all solution terms, including the leading one. -/
theorem degree_le (hp : p ≤ β) (hβ : β < 2) {a b : Forest}
    (hb : b ∈ (regrade p β J (basis a)).coeff.support) : degree β a ≤ degree p b :=
  (weak_comparison hp (error_support hp hβ J a) hb).2

/-- The same comparison for the corresponding noise-rooted terms. -/
theorem noise_degree_le (hp : p ≤ β) (hβ : β < 2) {a b : Forest}
    (hb : b ∈ (regrade p β J (basis a)).coeff.support) :
    Symbol.degree β (.noise a) ≤ Symbol.degree p (.noise b) :=
  sub_le_sub (degree_le hp hβ hb) hp

theorem fix_polynomial (hp : p ≤ β) (hβ : β < 2) (J : Forest → Series)
    {a : Forest} (ha : a.counts.2 = 0) : regrade p β J (basis a) = basis a := by
  apply sub_eq_zero.mp
  rw [← MonoidAlgebra.coeff_eq_zero, ← Finsupp.support_eq_empty]
  exact Finset.eq_empty_iff_forall_notMem.mpr fun b hb ↦
    Nat.not_lt_zero _ (ha ▸ (error_support hp hβ J a b hb).1)

/-- The constant and `I Ξ` coefficients are unchanged on basis vectors. -/
theorem coeff_eq_of_no_polynomial (hp : p ≤ β) (hβ : β < 2) (J : Forest → Series)
    (a : Forest) {b : Forest} (hb : b.counts.1 = 0) :
    (regrade p β J (basis a)).coeff b = (basis a).coeff b := by
  have h : b ∉ (regrade p β J (basis a) - basis a).coeff.support :=
    fun h ↦ Nat.not_lt_zero _ (hb ▸ (error_support hp hβ J a b h).2.1)
  rw [Finsupp.mem_support_iff, MonoidAlgebra.coeff_sub, Finsupp.sub_apply, not_ne_iff,
    sub_eq_zero] at h
  exact h

theorem fix_integrated_noise (hp : 1 < p) (hβ : β < 2) (J : Forest → Series) :
    regrade p β J (basis (integrate 1)) = basis (integrate 1) := by
  rw [regrade_integrate, map_one, map_one]
  have hzero : restored p (degree β (integrate 1)) J 1 = 0 := by
    rw [← MonoidAlgebra.coeff_eq_zero, ← Finsupp.support_eq_empty]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro b hb
    obtain ⟨hj, hdeg⟩ := mem_restored.mp hb
    obtain ⟨_, a, ha, hlt⟩ := mem_oldJet hj
    have ha' : a = 1 := mem_basis (a := 1) (by rwa [map_one])
    rw [ha', degree_integrate, degree_one] at hlt
    rw [degree_integrate, degree_one] at hdeg
    have hpos : 0 < b.counts.1 := Nat.cast_pos.mp (show (0 : ℝ) < b.counts.1 by linarith)
    have h₁ : (1 : ℝ) ≤ b.counts.1 := by exact_mod_cast hpos
    linarith
  rw [hzero, add_zero]
  simpa only [map_one] using graft_basis 1

/-- The off-diagonal part of the linear change of basis. -/
def error (p β : ℝ) (J : Forest → Series) : Series →ₗ[ℝ] Series :=
  (regrade p β J).toLinearMap - LinearMap.id

theorem error_apply (v : Series) : error p β J v = regrade p β J v - v := rfl

/-- Diagonal data depend only on the unit and the integrated-noise coefficient.
In fact every coefficient with no polynomial decoration is unchanged. -/
theorem coeff_eq (hp : p ≤ β) (hβ : β < 2) (J : Forest → Series)
    (v : Series) {b : Forest} (hb : b.counts.1 = 0) :
    (regrade p β J v).coeff b = v.coeff b := by
  have h : b ∉ (error p β J v).coeff.support := by
    intro h
    obtain ⟨a, _, ha⟩ := mem_image (error p β J) h
    rw [error_apply, MonoidAlgebra.coeff_sub, Finsupp.mem_support_iff, Finsupp.sub_apply,
      coeff_eq_of_no_polynomial hp hβ J a hb, sub_self] at ha
    exact ha rfl
  rw [error_apply, Finsupp.mem_support_iff, MonoidAlgebra.coeff_sub, Finsupp.sub_apply,
    not_ne_iff, sub_eq_zero] at h
  exact h

theorem diagonal_coeffs (hp : p ≤ β) (hβ : β < 2) (J : Forest → Series) (v : Series) :
    (regrade p β J v).coeff 1 = v.coeff 1 ∧
      (regrade p β J v).coeff (integrate 1) = v.coeff (integrate 1) :=
  ⟨coeff_eq hp hβ J v rfl, coeff_eq hp hβ J v (by simp)⟩

theorem error_lowers (hp : p ≤ β) (hβ : β < 2) (J : Forest → Series) {v : Series} {n : ℕ}
    (hv : ∀ a ∈ v.coeff.support, a.counts.2 < n + 1) :
    ∀ b ∈ (error p β J v).coeff.support, b.counts.2 < n := by
  intro b hb
  obtain ⟨a, ha, he⟩ := mem_image (error p β J) hb
  exact (error_support hp hβ J a b he).1.trans_le (Nat.le_of_lt_succ (hv a ha))

theorem zero_of_bound {v : Series} (hv : ∀ a ∈ v.coeff.support, a.counts.2 < 0) :
    v = 0 := by
  rw [← MonoidAlgebra.coeff_eq_zero, ← Finsupp.support_eq_empty]
  exact Finset.eq_empty_iff_forall_notMem.mpr fun a ha ↦ Nat.not_lt_zero _ (hv a ha)

private theorem finite_bound (v : Series) :
    ∃ n : ℕ, ∀ a ∈ v.coeff.support, a.counts.2 < n :=
  ⟨v.coeff.support.sup (fun a ↦ a.counts.2) + 1,
    fun _ ha ↦ Nat.lt_succ_of_le (Finset.le_sup (f := fun a ↦ a.counts.2) ha)⟩

/-- Solving for the inverse terminates after finitely many corrections on
every finite input, without a common cutoff on all symbols. -/
theorem regrade_bijective (hp : p ≤ β) (hβ : β < 2) (J : Forest → Series) :
    Function.Bijective (regrade p β J) := by
  have aux (n : ℕ) (v : Series) (hv : ∀ a ∈ v.coeff.support, a.counts.2 < n) :
      (regrade p β J v = 0 → v = 0) ∧ ∃ w, regrade p β J w = v := by
    induction n generalizing v with
    | zero =>
      rw [zero_of_bound hv]
      exact ⟨fun _ ↦ rfl, 0, map_zero _⟩
    | succ n ih =>
      obtain ⟨hinj, w, hw⟩ := ih (error p β J v) (error_lowers hp hβ J hv)
      rw [error_apply] at hinj hw
      constructor
      · intro h
        have h' := hinj (by rw [h, map_sub, map_zero, h, sub_zero])
        simpa only [h, zero_sub, neg_eq_zero] using h'
      · exact ⟨v - w, by rw [map_sub, hw, sub_sub_cancel]⟩
  constructor
  · intro x y h
    obtain ⟨n, hn⟩ := finite_bound (x - y)
    exact sub_eq_zero.mp ((aux n _ hn).1 (by rw [map_sub, h, sub_self]))
  · intro v
    obtain ⟨n, hn⟩ := finite_bound v
    exact (aux n _ hn).2

/-- Invertible multiplicative change of coordinates at a fixed base point. -/
def equivalence (hp : p ≤ β) (hβ : β < 2) (J : Forest → Series) : Series ≃ₐ[ℝ] Series :=
  AlgEquiv.ofBijective (regrade p β J) (regrade_bijective hp hβ J)

/-- The new Taylor jet extends the componentwise projection linearly. -/
def newJet (p β : ℝ) (J : Forest → Series) : Series →ₗ[ℝ] Series :=
  extend fun a ↦ jetBelow (degree β (integrate a)) (oldJet p J (regrade p β J (basis a)))

theorem regrade_graft (p β : ℝ) (J : Forest → Series) (v : Series) :
    regrade p β J (graft v) =
      graft (regrade p β J v) + oldJet p J (regrade p β J v) - newJet p β J v := by
  induction v using MonoidAlgebra.induction_on with
  | of a =>
    change regrade p β J (graft (basis a)) =
      graft (regrade p β J (basis a)) + oldJet p J (regrade p β J (basis a)) -
        newJet p β J (basis a)
    rw [graft_basis, newJet, extend_basis, change_formula]
  | add v w hv hw =>
    simp only [map_add, hv, hw]
    abel
  | smul r v hv => simp only [map_smul, hv, smul_add, smul_sub]

theorem fix_newJet (hp : p ≤ β) (hβ : β < 2) (J : Forest → Series) (v : Series) :
    regrade p β J (newJet p β J v) = newJet p β J v := by
  apply sub_eq_zero.mp
  rw [← MonoidAlgebra.coeff_eq_zero, ← Finsupp.support_eq_empty]
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro b hb
  obtain ⟨a, ha, he⟩ := mem_image (error p β J) (v := newJet p β J v) hb
  obtain ⟨c, _, hc⟩ := mem_image (newJet p β J) ha
  rw [newJet, extend_basis, mem_jetBelow] at hc
  rw [error_apply, fix_polynomial hp hβ J hc.2.1, sub_self] at he
  simp at he

section Transport

variable (hp : p ≤ β) (hβ : β < 2) (Jw Jz : Forest → Series)

/-- The conjugated re-expansion from base point z to w. -/
def transport (Γ : Series →ₗ[ℝ] Series) : Series →ₗ[ℝ] Series :=
  (equivalence hp hβ Jw).symm.toLinearEquiv.toLinearMap.comp
    (Γ.comp (regrade p β Jz).toLinearMap)

theorem intertwine (Γ : Series →ₗ[ℝ] Series) (v : Series) :
    regrade p β Jw (transport hp hβ Jw Jz Γ v) = Γ (regrade p β Jz v) :=
  (equivalence hp hβ Jw).apply_symm_apply _

theorem transport_id (v : Series) :
    transport hp hβ Jz Jz LinearMap.id v = v :=
  (equivalence hp hβ Jz).symm_apply_apply _

theorem transport_comp (Jy : Forest → Series) (Γ Δ : Series →ₗ[ℝ] Series) (v : Series) :
    transport hp hβ Jw Jy Γ (transport hp hβ Jy Jz Δ v) =
      transport hp hβ Jw Jz (Γ.comp Δ) v := by
  apply (regrade_bijective hp hβ Jw).injective
  rw [intertwine, intertwine, intertwine]
  rfl

/-- Cancellation of the two old jets in the re-expansion identity. -/
theorem transport_graft (Γ : Series →ₗ[ℝ] Series)
    (hΓ : ∀ v, Γ (graft v) = graft (Γ v) + oldJet p Jw (Γ v) - Γ (oldJet p Jz v))
    (v : Series) :
    transport hp hβ Jw Jz Γ (graft v) = graft (transport hp hβ Jw Jz Γ v) +
      newJet p β Jw (transport hp hβ Jw Jz Γ v) - transport hp hβ Jw Jz Γ (newJet p β Jz v) := by
  apply (regrade_bijective hp hβ Jw).injective
  rw [intertwine, regrade_graft, map_sub, map_add, hΓ, map_sub, map_add,
    regrade_graft, fix_newJet hp hβ, intertwine, intertwine, fix_newJet hp hβ]
  abel

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The model consistency relation is preserved by conjugation. -/
theorem transport_consistency (Γ : Series →ₗ[ℝ] Series) (Pw Pz : Series →ₗ[ℝ] E)
    (h : ∀ v, Pw (Γ v) = Pz v) (v : Series) :
    Pw (regrade p β Jw (transport hp hβ Jw Jz Γ v)) = Pz (regrade p β Jz v) := by
  rw [intertwine, h]

include hp hβ in
/-- Conditional only on the original integration identity, the new one has
exactly the projected Taylor term, even when the new cutoff is an integer. -/
theorem regrade_integration (PA PB : Series →ₗ[ℝ] E) (K : E → E)
    (h : ∀ v, PA (graft v) = K (PB v) - PA (oldJet p Jz v)) (v : Series) :
    PA (regrade p β Jz (graft v)) =
      K (PB (regrade p β Jz v)) - PA (regrade p β Jz (newJet p β Jz v)) := by
  rw [regrade_graft, map_sub, map_add, h, sub_add_cancel, fix_newJet hp hβ]

end Transport

end GPAM.Symbols.Regrading
