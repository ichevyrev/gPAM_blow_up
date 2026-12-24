module

public import GPAM.PlaneTest
public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Compact approximations to Schwartz tests

Only the first two spatial derivatives enter the compact-test estimates.
The difference of consecutive dyadic cutoffs vanishes on the inner ball,
so the weighted seminorms yield an extra eight powers of decay.
-/

@[expose] public section
noncomputable section

open Set Filter Topology Real SchwartzMap LineDeriv
open scoped ContDiff

namespace GPAM.Schwartz

abbrev Test := 𝓢(ℝ × ℝ, ℝ)
abbrev XY := ℝ × ℝ

def Dx : Test →L[ℝ] Test := lineDerivOpCLM ℝ Test ((0,1) : XY)

def gauge (k : ℕ) (f : Test) : ℝ :=
  SchwartzMap.seminorm ℝ k 0 f + SchwartzMap.seminorm ℝ k 0 (Dx f) + SchwartzMap.seminorm ℝ k 0 (Dx (Dx f))

theorem gauge_nonneg (k : ℕ) (f : Test) : 0 ≤ gauge k f := by
  unfold gauge
  exact add_nonneg (add_nonneg (apply_nonneg _ _) (apply_nonneg _ _)) (apply_nonneg _ _)

@[simp] theorem gauge_zero (k : ℕ) : gauge k 0 = 0 := by simp [gauge]

theorem gauge_continuous (k : ℕ) : Continuous (gauge k) := by
  have hc : Continuous (SchwartzMap.seminorm ℝ k 0 : Test → ℝ) :=
    (schwartz_withSeminorms ℝ XY ℝ).continuous_seminorm (k,0)
  exact (hc.add (hc.comp Dx.continuous)).add (hc.comp (Dx.continuous.comp Dx.continuous))

def b : ContDiffBump (0 : XY) := ⟨1,2,by norm_num,by norm_num⟩

def bump : PlaneTest where
  toFun := b
  contDiff' := b.contDiff
  hasCompactSupport' := b.hasCompactSupport
  tsupport_subset' := subset_univ _

def mult (χ : PlaneTest) (a : ℝ) (ha : 0 < a) (f : Test) : PlaneTest where
  toFun p := χ (a • p) * f p
  contDiff' := (χ.contDiff.comp (show ContDiff ℝ ∞ (fun x : XY => a • x) by fun_prop)).mul (f.smooth _)
  hasCompactSupport' :=
    (χ.hasCompactSupport.comp_homeomorph (Homeomorph.smul (Units.mk0 a ha.ne'))).mul_right
  tsupport_subset' := subset_univ _

theorem dx_apply (φ : PlaneTest) (p : XY) :
    PlaneTest.dx φ p = fderiv ℝ φ p (0,1) := by
  rw [PlaneTest.dx, TestFunction.lineDerivCLM_eq_fderivCLM,
    TestFunction.fderivCLM_apply_of_le _ (by simp)]

theorem mult_dx (χ : PlaneTest) (a : ℝ) (ha : 0 < a) (f : Test) :
    PlaneTest.dx (mult χ a ha f) =
      mult χ a ha (Dx f) + a • mult (PlaneTest.dx χ) a ha f := by
  apply TestFunction.ext
  intro p
  rw [dx_apply]
  have hc := (χ.contDiff.differentiable (by simp) (a • p)).hasFDerivAt
  have hd := hc.comp p ((hasFDerivAt_id p).const_smul a)
  have he := (hd.mul (f.hasFDerivAt p)).fderiv
  change fderiv ℝ ((χ ∘ (fun x : XY => a • x)) * (⇑f)) p _ =
    χ (a • p) * fderiv ℝ f p (0,1) + a * (PlaneTest.dx χ (a • p) * f p)
  rw [he,dx_apply]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, map_smul,
    Function.comp_apply, smul_eq_mul]
  ring

theorem dx_support (φ : PlaneTest) : tsupport (PlaneTest.dx φ) ⊆ tsupport φ := by
  refine closure_minimal ?_ (isClosed_tsupport _)
  intro p hp
  by_contra ht
  have hd : p ∉ tsupport (fderiv ℝ φ) := fun h => ht (tsupport_fderiv_subset ℝ h)
  apply hp
  rw [dx_apply,image_eq_zero_of_notMem_tsupport hd]
  rfl

theorem size_bound {φ : PlaneTest} {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ p ∈ tsupport φ, |φ p| ≤ A ∧ |PlaneTest.dx φ p| ≤ A ∧
      |PlaneTest.dx (PlaneTest.dx φ) p| ≤ A) : φ.size ≤ A := by
  have aux (ψ : PlaneTest) (hs : tsupport ψ ⊆ tsupport φ)
      (hb : ∀ p ∈ tsupport φ, |ψ p| ≤ A) : ‖PlaneTest.supCLM ψ‖ ≤ A := by
    refine (BoundedContinuousFunction.norm_le hA).mpr fun p => ?_
    change |ψ p| ≤ A
    by_cases hp : p ∈ tsupport ψ
    · exact hb p (hs hp)
    rw [image_eq_zero_of_notMem_tsupport hp, abs_zero]
    exact hA
  exact max_le (aux φ (Subset.rfl) (fun p hp => (h p hp).1))
    (max_le (aux _ (dx_support φ) (fun p hp => (h p hp).2.1))
      (aux _ ((dx_support _).trans (dx_support φ)) (fun p hp => (h p hp).2.2)))

theorem mult_bound (χ : PlaneTest) (a : ℝ) (ha : 0 < a) (ha' : a ≤ 1) (f : Test)
    {k : ℕ} {R : ℝ} (hR : 0 < R)
    (hs : ∀ p ∈ tsupport (mult χ a ha f), R^k ≤ ‖p‖^k) :
    (mult χ a ha f).size ≤ 4 * χ.size * (gauge k f / R^k) := by
  have hc := χ.size_nonneg
  have hg := gauge_nonneg k f
  apply size_bound (by positivity)
  intro p hp
  let B := gauge k f / R^k
  let A := χ.size * B
  have hB : 0 ≤ B := by unfold B; positivity
  have hA : 0 ≤ A := mul_nonneg hc hB
  have aux (u : Test) (hu : SchwartzMap.seminorm ℝ k 0 u ≤ gauge k f) : |u p| ≤ B := by
    unfold B
    rw [le_div_iff₀' (by positivity : 0 < R^k)]
    exact (mul_le_mul_of_nonneg_right (hs p hp) (abs_nonneg _)).trans
      ((norm_pow_mul_le_seminorm ℝ u k p).trans hu)
  have hpos (u : Test) : 0 ≤ SchwartzMap.seminorm ℝ k 0 u := apply_nonneg _ _
  have f₀ := aux f (by unfold gauge; linarith [hpos (Dx f), hpos (Dx (Dx f))])
  have f₁ := aux (Dx f) (by unfold gauge; linarith [hpos f,hpos (Dx (Dx f))])
  have f₂ := aux (Dx (Dx f)) (by unfold gauge; linarith [hpos f, hpos (Dx f)])
  have hmul {ψ : PlaneTest} {u : Test} (hψ : |ψ (a • p)| ≤ χ.size) (hu : |u p| ≤ B) :
      |mult ψ a ha u p| ≤ A := by
    change |ψ (a • p) * u p| ≤ _
    rw [abs_mul]
    exact mul_le_mul hψ hu (abs_nonneg _) hc
  have hsum {u v : ℝ} {M : ℝ} (hu : |u| ≤ M) (hv : |v| ≤ M) :
      |u + a*v| ≤ 2*M := by
    refine (abs_add_le ..).trans ?_
    rw [abs_mul,abs_of_pos ha,two_mul]
    exact add_le_add hu ((mul_le_of_le_one_left (abs_nonneg _) ha').trans hv)
  have h₀ := hmul (χ.le_size _) f₀
  have h₁ := hmul (χ.le_size _) f₁
  have h₂ := hmul (χ.le_size _) f₂
  have h₃ := hmul (χ.dx_le_size _) f₀
  have h₄ := hmul (χ.dx_le_size _) f₁
  have h₅ := hmul (χ.dx_dx_le_size _) f₀
  rw [mul_assoc]
  simp only [mult_dx,map_add,map_smul,add_apply,smul_apply,smul_eq_mul]
  exact ⟨h₀.trans (by change A ≤ 4 * A; linarith),
    (hsum h₁ h₃).trans (by change 2*A ≤ 4*A; linarith),
    (hsum (hsum h₂ h₄) (hsum h₄ h₅)).trans_eq (by change 2*(2*A) = 4*A; ring)⟩

def halfBump : PlaneTest where
  toFun p := bump ((2:ℝ)⁻¹ • p)
  contDiff' := bump.contDiff.comp (show ContDiff ℝ ∞ (fun x : XY => (2:ℝ)⁻¹ • x) by fun_prop)
  hasCompactSupport' :=
    bump.hasCompactSupport.comp_homeomorph (Homeomorph.smul (Units.mk0 (2:ℝ)⁻¹ (by norm_num)))
  tsupport_subset' := subset_univ _

def ringBump : PlaneTest := halfBump - bump

def cut (n : ℕ) (f : Test) : PlaneTest := mult bump ((2:ℝ)^n)⁻¹ (by positivity) f

theorem cut_apply (n : ℕ) (f : Test) (p : XY) :
    cut n f p = b (((2:ℝ)^n)⁻¹ • p) * f p := rfl

theorem cut_sub (n : ℕ) (f : Test) :
    cut (n+1) f - cut n f = mult ringBump ((2:ℝ)^n)⁻¹ (by positivity) f := by
  apply TestFunction.ext
  intro p
  change _ - _ = (b ((2:ℝ)⁻¹ • (((2:ℝ)^n)⁻¹ • p)) - b (((2:ℝ)^n)⁻¹ • p)) * f p
  rw [cut_apply,cut_apply,pow_succ,mul_inv_rev,smul_smul,sub_mul]

theorem cut_one (n : ℕ) (f : Test) {p : XY} (hp : ‖p‖ ≤ (2:ℝ)^n) :
    cut n f p = f p := by
  have he : b (((2:ℝ)^n)⁻¹ • p) = 1 := b.one_of_mem_closedBall (by
    rw [Metric.mem_closedBall,dist_zero_right,norm_smul,norm_eq_abs,abs_of_pos (by positivity),
      inv_mul_le_iff₀ (by positivity)]
    simpa [b] using hp)
  rw [cut_apply,he,one_mul]

theorem cut_zero (n : ℕ) (f : Test) {p : XY} (hp : 2 * (2:ℝ)^n ≤ ‖p‖) :
    cut n f p = 0 := by
  have he : b (((2:ℝ)^n)⁻¹ • p) = 0 := b.zero_of_le_dist (by
    rw [dist_zero_right,norm_smul,norm_eq_abs,abs_of_pos (by positivity),
      le_inv_mul_iff₀ (by positivity)]
    simpa [b,mul_comm] using hp)
  rw [cut_apply,he,zero_mul]

theorem cut_support (f : Test) : ∀ p ∈ tsupport (cut 0 f), ‖p‖ ≤ 2 := by
  refine closure_minimal ?_ (isClosed_le continuous_norm continuous_const)
  intro p hp
  exact le_of_not_gt (fun h => hp (cut_zero 0 f (by simpa using h.le)))

theorem cut_sub_support (n : ℕ) (f : Test) :
    ∀ p ∈ tsupport (cut (n+1) f - cut n f),
      (2:ℝ)^n ≤ ‖p‖ ∧ ‖p‖ ≤ 4 * (2:ℝ)^n := by
  refine closure_minimal ?_ ((isClosed_le continuous_const continuous_norm).inter
    (isClosed_le continuous_norm continuous_const))
  intro p hp
  change cut (n+1) f p - cut n f p ≠ 0 at hp
  have h : 0 < (2:ℝ)^n := by positivity
  constructor
  · apply le_of_not_gt
    intro ht
    apply hp
    rw [cut_one _ _ ht.le,cut_one (n+1) _ (by rw [pow_succ]; linarith),sub_self]
  apply le_of_not_gt
  intro ht
  apply hp
  rw [cut_zero (n+1) _ (by rw [pow_succ]; linarith),cut_zero n _ (by linarith),sub_self]

theorem cut_size (f : Test) : (cut 0 f).size ≤ 4 * bump.size * gauge 0 f := by
  refine (mult_bound bump ((2:ℝ)^0)⁻¹ (by norm_num) (by norm_num) f (k := 0) (R := 1)
    zero_lt_one (fun _ _ => by simp)).trans_eq ?_
  simp only [pow_zero,div_one]

theorem cut_sub_size (n : ℕ) (f : Test) :
    (cut (n+1) f - cut n f).size ≤ 4 * ringBump.size * (gauge 8 f / ((2:ℝ)^n)^8) := by
  rw [cut_sub]
  refine mult_bound ringBump _ _ (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))) f
    (by positivity) ?_
  rw [← cut_sub]
  exact fun p hp => pow_le_pow_left₀ (by positivity) (cut_sub_support n f p hp).1 _

end GPAM.Schwartz
