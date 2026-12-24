module

public import GPAM.BesovTests
public import GPAM.SpatialTests
import GPAM.Grid
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Time slicing on order-two tests

Lemma 3.1 of `counterexample.tex`. A spatial distribution acts on the
cover. No periodicity is needed. The time bound has a common exceptional
null set for all spatial tests and scales, and measurability is only
required against each fixed test.
-/

@[expose] public section
noncomputable section

open Set Real Filter Topology MeasureTheory TopologicalSpace
open scoped Distributions BoundedContinuousFunction

namespace GPAM

abbrev SpatialTestTwo := 𝓓^{2}((⊤ : Opens ℝ), ℝ)
abbrev SpatialDistributionTwo := 𝓓'^{2}((⊤ : Opens ℝ), ℝ)

/-- The spatial test has mass normalization δ⁻¹. -/
def UnitSlice.rescaled {φ : ℝ → ℝ} (hφ : UnitSlice φ) {δ : ℝ}
    (hd : 0 < δ) (y : ℝ) : SpatialTestTwo where
  toFun := spatialTest δ y φ
  contDiff' := by
    rw [spatialTest_eq hd]
    exact contDiff_const.mul (hφ.smooth_testSlice _ _)
  hasCompactSupport' := by
    rw [spatialTest_eq hd]
    exact (hφ.compact_testSlice hd y).mul_left
  tsupport_subset' := subset_univ _

/-- The spatial restriction of an arbitrary plane test. -/
def PlaneTestTwo.slice (φ : PlaneTestTwo) (t : ℝ) : SpatialTestTwo where
  toFun x := φ (t,x)
  contDiff' := φ.contDiff.comp (contDiff_const.prodMk contDiff_id)
  hasCompactSupport' := HasCompactSupport.of_support_subset_isCompact
    (φ.hasCompactSupport.isCompact.image continuous_snd)
    (fun x hx => ⟨(t,x),subset_tsupport _ hx,rfl⟩)
  tsupport_subset' := subset_univ _

/-- The test norm at a single time, with small scales including one. -/
def SpatialTested (D : SpatialDistributionTwo) (σ B : ℝ) : Prop :=
  ∀ (φ : ℝ → ℝ) (hφ : UnitSlice φ) (δ : ℝ) (hd : 0 < δ), δ ≤ 1 →
    ∀ y, |D (hφ.rescaled hd y)| ≤ B * δ ^ σ

namespace TimeSlicing

variable {h : ℝ → SpatialDistributionTwo} {σ B δ α A : ℝ}

/-- The distribution pairing before scaling, integrating in time. -/
def pair (h : ℝ → SpatialDistributionTwo) (φ : PlaneTestTwo) : ℝ :=
  ∫ t, h t (φ.slice t)

private theorem rescaled_slice (φ : PlaneTestTwo) (hφ : UnitTest (fun t x => φ (t,x)))
    (hd : 0 < δ) (s y r : ℝ) :
    (hφ.slice r).rescaled hd y =
      δ ^ 2 • (φ.rescaled hφ hd s y).slice (s + δ^2*r) := by
  apply TestFunction.ext
  intro x
  change spatialTest δ y (fun x => φ (r,x)) x = δ ^ 2 * testSlice δ y
    (fun x => φ (((s+δ^2*r)-s)/δ^2,x)) x
  rw [spatialTest_eq hd, add_sub_cancel_left, mul_div_cancel_left₀ _ (by positivity)]

/-- Change variables t = s + δ²r. The factor δ² exactly converts the
parabolic normalization into the spatial one. -/
theorem slicing (h : ℝ → SpatialDistributionTwo) (φ : PlaneTestTwo)
    (hφ : UnitTest (fun t x => φ (t,x))) (hd : 0 < δ) (s y : ℝ) :
    pair h (φ.rescaled hφ hd s y) =
      ∫ r in Icc (-1 : ℝ) 1, h (s+δ^2*r) ((hφ.slice r).rescaled hd y) := by
  let f (t : ℝ) := h t ((φ.rescaled hφ hd s y).slice t)
  have hz (r : ℝ) (hr : r ∉ Icc (-1 : ℝ) 1) :
      h (s+δ^2*r) ((hφ.slice r).rescaled hd y) = 0 := by
    have e : (hφ.slice r).rescaled hd y = 0 := by
      apply TestFunction.ext
      intro x
      change δ⁻¹ * φ (r,(x-y)/δ) = 0
      rw [show φ (r,(x-y)/δ) = 0 from congrFun (hφ.time_support r hr) _,mul_zero]
    rw [e,map_zero]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  simp_rw [rescaled_slice φ hφ hd s y,map_smul,smul_eq_mul]
  change (∫ t, f t) = ∫ r, δ ^ 2 * f (s+δ^2*r)
  rw [integral_const_mul,Measure.integral_comp_mul_left (fun t => f (s+t)) (δ^2),
    integral_add_left_eq_self,smul_eq_mul,abs_of_pos (by positivity),
    mul_inv_cancel_left₀ (by positivity)]

/-- Restricting the hypotheses to the actual time support suffices. -/
theorem weighted_le (φ : PlaneTestTwo) (hφ : UnitTest (fun t x => φ (t,x)))
    (hd : 0 < δ) (hd' : δ ≤ 1) (s y : ℝ)
    (hh : ∀ᵐ t : ℝ, |t-s| ≤ δ^2 → SpatialTested (h t) σ B)
    {w : ℝ → ℝ} (hw : ∀ t, |t-s| ≤ δ^2 → |w t| ≤ A) :
    |pair (fun t => w t • h t) (φ.rescaled hφ hd s y)| ≤ 2 * A * B * δ ^ σ := by
  have ha := (abs_nonneg _).trans (hw s (by simpa using sq_nonneg δ))
  have hm : QuasiMeasurePreserving (fun r => s+δ^2*r) volume volume :=
    (quasiMeasurePreserving_add_left volume s).comp
      (Measure.quasiMeasurePreserving_smul _ (by positivity : δ^2 ≠ 0))
  rw [slicing,← norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const_ae (C := A * (B * δ ^ σ))
    isCompact_Icc.measure_lt_top ?_).trans_eq ?_
  · filter_upwards [ae_restrict_of_ae (hm.ae hh),ae_restrict_mem measurableSet_Icc] with r hr hrr
    have hu : |s+δ^2*r-s| ≤ δ^2 := by
      rw [add_sub_cancel_left,abs_mul,abs_of_nonneg (sq_nonneg _)]
      exact mul_le_of_le_one_right (sq_nonneg δ) (abs_le.mpr hrr)
    change ‖w (s+δ^2*r) * h (s+δ^2*r) _‖ ≤ _
    rw [norm_eq_abs,abs_mul]
    exact mul_le_mul (hw _ hu) (hr hu _ (hφ.slice _) _ hd hd' y) (abs_nonneg _) ha
  rw [volume_real_Icc_of_le (by norm_num : (-1:ℝ) ≤ 1)]
  ring

/-- Embedding and centred multiplier on a strip. Only the time Hölder
estimate at the spatial centre is used on the enlarged strip. -/
theorem strip {a b : ℝ} (hh : ∀ᵐ t : ℝ, t ∈ Icc (a-1) (b+1) → SpatialTested (h t) σ B)
    {Q : ℝ → ℝ → ℝ} (ha : 0 ≤ α) (hA : 0 ≤ A)
    (hq : ∀ t ∈ Icc (a-1) (b+1), ∀ s ∈ Icc a b, ∀ y,
      |Q t y - Q s y| ≤ A * parabolicDist t y s y ^ α)
    (φ : PlaneTestTwo) (hφ : UnitTest (fun t x => φ (t,x)))
    (hd : 0 < δ) (hd' : δ ≤ 1) {s : ℝ} (hs : s ∈ Icc a b) (y : ℝ) :
    |pair h (φ.rescaled hφ hd s y)| ≤ 2 * B * δ ^ σ ∧
    |pair (fun t => (Q t y - Q s y) • h t) (φ.rescaled hφ hd s y)| ≤
      2 * A * B * δ ^ (α+σ) := by
  have hmem {t : ℝ} (ht : |t-s| ≤ δ^2) : t ∈ Icc (a-1) (b+1) := by
    obtain ⟨hl,hu⟩ := abs_le.mp ht
    have := pow_le_one₀ hd.le hd' (n := 2)
    exact ⟨by linarith [hs.1],by linarith [hs.2]⟩
  have hb : ∀ᵐ t : ℝ, |t-s| ≤ δ^2 → SpatialTested (h t) σ B := by
    filter_upwards [hh] with t ht hu using ht (hmem hu)
  constructor
  · simpa only [one_smul,mul_one] using weighted_le φ hφ hd hd' s y hb
      (w := fun _ => 1) (A := 1) (fun _ _ => le_of_eq (abs_one))
  have hw (t : ℝ) (ht : |t-s| ≤ δ^2) : |Q t y - Q s y| ≤ A * δ^α := by
    refine (hq t (hmem ht) s hs y).trans
      (mul_le_mul_of_nonneg_left (rpow_le_rpow (parabolicDist_nonneg ..) ?_ ha) hA)
    simpa [parabolicDist] using sqrt_le_iff.mpr ⟨hd.le,ht⟩
  refine (weighted_le φ hφ hd hd' s y hb hw).trans_eq ?_
  rw [rpow_add hd]
  ring

/-- The uniform estimates, with no restriction on the time centre. -/
theorem uniform (hh : ∀ᵐ t : ℝ, SpatialTested (h t) σ B)
    {Q : ℝ → ℝ → ℝ} (ha : 0 ≤ α) (hq : ParabolicHolder Q α A)
    (φ : PlaneTestTwo) (hφ : UnitTest (fun t x => φ (t,x)))
    (hd : 0 < δ) (hd' : δ ≤ 1) (s y : ℝ) :
    |pair h (φ.rescaled hφ hd s y)| ≤ 2 * B * δ ^ σ ∧
    |pair (fun t => (Q t y - Q s y) • h t) (φ.rescaled hφ hd s y)| ≤
      2 * A * B * δ ^ (α+σ) :=
  strip (a := s) (b := s) (hh.mono fun _ ht _ => ht) ha
    ((abs_nonneg _).trans (hq.bound s y)) (fun t _ u _ x => hq.holder t x u x)
    φ hφ hd hd' ⟨le_rfl,le_rfl⟩ y

open Reconstruction

/-- A finite partition of unity converts the estimate at scale one
to a uniform order-two estimate on each fixed spatial compact. -/
theorem compact_bound (σ B R : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ D, SpatialTested D σ B →
      ∀ ψ : SpatialTestTwo, (∀ x, ψ x ≠ 0 → |x| ≤ R) →
      ∀ M : ℝ, 0 < M → (∀ x, |ψ x| ≤ M ∧ |deriv ψ x| ≤ M ∧
        |deriv (deriv ψ) x| ≤ M) → |D ψ| ≤ C * M := by
  obtain ⟨a,w,ha,hw,hsum⟩ := exists_tile
  obtain ⟨L,hL⟩ := exists_nat_gt (max 1 R)
  have hl : 1 ≤ L := by exact_mod_cast ((le_max_left ..).trans hL.le : (1:ℝ) ≤ L)
  have hp : 0 < (L:ℝ) := by exact_mod_cast hl
  let I := Finset.range (2*L+1)
  let c (i : ℕ) := (L:ℝ) * node L i
  have hn : 0 ≤ (I.card:ℝ) := Nat.cast_nonneg _
  refine ⟨4 * (I.card * |B| + 1) / a,by positivity,?_⟩
  intro D hD ψ hψ M hM hder
  let m (i : ℕ) (u : ℝ) := (4*M)⁻¹ * ψ (u+c i)
  have hb (x : ℝ) (hx : |x| ≤ M) : |(4*M)⁻¹ * x| ≤ 1/4 := by
    rw [abs_mul,abs_of_pos (by positivity : 0 < (4*M)⁻¹),inv_mul_le_iff₀ (by positivity)]
    linarith
  have hu (i : ℕ) : UnitSlice (fun u => m i u * w u) := by
    have hc : ContDiff ℝ 2 ψ := ψ.contDiff
    have he : deriv (m i) = fun u => (4*M)⁻¹ * deriv ψ (u+c i) := by
      unfold m
      rw [deriv_const_mul_field']
      exact funext fun u => congrArg ((4*M)⁻¹ * ·) (deriv_comp_add_const ψ _ u)
    refine hw.mul_quarter (by unfold m; fun_prop) (fun u _ => hb _ (hder _).1) ?_ ?_
    · rw [he]
      exact fun u _ => hb _ (hder _).2.1
    rw [he,deriv_const_mul_field']
    intro u _
    dsimp only
    rw [deriv_comp_add_const]
    exact hb _ (hder _).2.2
  let d (i : ℕ) := (hu i).rescaled zero_lt_one (c i)
  have he : ∑ i ∈ I, d i = ((4*M)⁻¹ * a) • ψ := by
    apply TestFunction.ext
    intro x
    let e : SpatialTestTwo →ₗ[ℝ] ℝ :=
      { toFun := fun f => f x, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    change e (∑ i ∈ I, d i) = (4*M)⁻¹ * a * ψ x
    rw [map_sum]
    have hx (i : ℕ) : e (d i) = (4*M)⁻¹ * ψ x * w ((L:ℝ) * (x/L-node L i)) := by
      change (1:ℝ)⁻¹ * (m i ((x-c i)/1) * w ((x-c i)/1)) = _
      simp only [inv_one,one_mul,div_one,m,sub_add_cancel,mul_sub,mul_div_cancel₀ _ hp.ne',c]
    simp_rw [hx]
    rw [← Finset.mul_sum]
    by_cases hz : ψ x = 0
    · simp [hz]
    have hs : x/L ∈ Icc (-1 : ℝ) 1 := by
      have hh := abs_le.mp ((hψ x hz).trans ((le_max_right ..).trans hL.le))
      rw [mem_Icc,le_div_iff₀ hp,div_le_iff₀ hp,neg_one_mul,one_mul]
      exact hh
    rw [hsum L hl _ hs]
    ring
  have hsum' : |D (∑ i ∈ I, d i)| ≤ I.card * |B| + 1 := by
    rw [map_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
      (g := fun _ => |B|) (fun i _ => ?_)).trans ?_)
    · simpa only [one_rpow,mul_one] using (hD _ (hu i) _ zero_lt_one le_rfl (c i)).trans
        (mul_le_mul_of_nonneg_right (le_abs_self B) (by positivity : 0 ≤ (1:ℝ)^σ))
    simp [nsmul_eq_mul]
  rw [he,map_smul,smul_eq_mul,abs_mul,abs_of_pos (by positivity : 0 < (4*M)⁻¹ * a),
    mul_assoc,inv_mul_le_iff₀ (by positivity)] at hsum'
  rw [div_mul_eq_mul_div,le_div_iff₀ ha]
  linarith

open Negative

private def dx : PlaneTestTwo →L[ℝ] 𝓓^{1}((⊤ : Opens Point), ℝ) :=
  TestFunction.lineDerivCLM ℝ (0,1)

private def dxx : PlaneTestTwo →L[ℝ] 𝓓^{0}((⊤ : Opens Point), ℝ) :=
  (TestFunction.lineDerivCLM ℝ (0,1)).comp dx

private theorem dx_apply (φ : PlaneTestTwo) (t x : ℝ) :
    dx φ (t,x) = deriv (φ.slice t) x := by
  rw [dx,TestFunction.lineDerivCLM_eq_fderivCLM,
    TestFunction.fderivCLM_apply_of_le _ (by norm_num)]
  have hd : HasDerivAt (fun y => (t,y)) (0,1) x :=
    (hasDerivAt_const _ t).prodMk (hasDerivAt_id' x)
  exact ((φ.contDiff.differentiable (by norm_num) (t,x)).hasFDerivAt.comp_hasDerivAt x hd).deriv.symm

private theorem dxx_apply (φ : PlaneTestTwo) (t x : ℝ) :
    dxx φ (t,x) = deriv (deriv (φ.slice t)) x := φ.dxx_apply t x

private theorem continuous_eval {D : SpatialDistributionTwo} (hD : SpatialTested D σ B)
    (φ : PlaneTestTwo) : Continuous (fun t => D (φ.slice t)) := by
  obtain ⟨R,hR⟩ := φ.hasCompactSupport.isCompact.isBounded.exists_norm_le
  obtain ⟨C,hC,hb⟩ := compact_bound σ B R
  rw [Metric.continuous_iff]
  intro s ε hε
  let M := ε / (2*C)
  have hM : 0 < M := by unfold M; positivity
  have hc {n : ℕ∞} (ψ : 𝓓^{n}((⊤ : Opens Point), ℝ)) :
      ∃ δ > 0, ∀ t, dist t s < δ → ∀ x, |ψ (t,x) - ψ (s,x)| ≤ M := by
    obtain ⟨δ,hd,hδ⟩ := Metric.uniformContinuous_iff.mp
      (ψ.hasCompactSupport.uniformContinuous_of_continuous ψ.continuous) M hM
    refine ⟨δ,hd,fun t ht x => ?_⟩
    rw [← Real.dist_eq]
    exact (hδ (by rwa [dist_prod_same_right])).le
  obtain ⟨a,ha,ha'⟩ := hc φ
  obtain ⟨b,hb',hb''⟩ := hc (dx φ)
  obtain ⟨c,hc',hc''⟩ := hc (dxx φ)
  refine ⟨min a (min b c),by positivity,fun t ht => ?_⟩
  rw [Real.dist_eq,← map_sub]
  have hs (x : ℝ) (hx : (φ.slice t - φ.slice s) x ≠ 0) : |x| ≤ R := by
    by_contra! h
    have hz (u : ℝ) : φ (u,x) = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro hu
      exact h.not_ge ((le_max_right ‖u‖ ‖x‖).trans (hR _ hu))
    exact hx (show φ (t,x) - φ (s,x) = 0 by rw [hz,hz,sub_self])
  refine (hb D hD _ hs M hM ?_).trans_lt ?_
  · obtain ⟨hta,htb,htc⟩ := (lt_min_iff.mp ht).imp_right lt_min_iff.mp
    have hd (u : ℝ) : ContDiff ℝ 2 (φ.slice u) := (φ.slice u).contDiff
    have eq : deriv ⇑(φ.slice t - φ.slice s) =
        deriv ⇑(φ.slice t) - deriv ⇑(φ.slice s) := by
      exact funext fun x => deriv_sub ((hd t).differentiable (by norm_num) x)
        ((hd s).differentiable (by norm_num) x)
    intro x
    refine ⟨ha' _ hta x,?_,?_⟩
    · rw [eq,Pi.sub_apply,← dx_apply,← dx_apply]
      exact hb'' _ htb x
    rw [eq,deriv_sub ((hd t).differentiable_deriv_two x) ((hd s).differentiable_deriv_two x),
      ← dxx_apply,← dxx_apply]
    exact hc'' _ htc x
  unfold M
  field_simp
  linarith

/-- Weak measurability suffices even for the varying test φ(t, ·).
Approximate the time parameter in that test by simple functions. -/
theorem measurable_slice (hm : ∀ ψ : SpatialTestTwo, AEStronglyMeasurable (fun t => h t ψ))
    (hh : ∀ᵐ t : ℝ, SpatialTested (h t) σ B) (φ : PlaneTestTwo) :
    AEStronglyMeasurable (fun t => h t (φ.slice t)) := by
  have hi : StronglyMeasurable (id : ℝ → ℝ) := stronglyMeasurable_id
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun n t => h t (φ.slice (hi.approx n t))) ?_ ?_
  · intro n
    let u := hi.approx n
    let v (s : ℝ) := (u ⁻¹' {s}).indicator (fun t => h t (φ.slice s))
    refine (Finset.aestronglyMeasurable_fun_sum u.range (f := v)
      (fun s _ => (hm _).indicator (u.measurableSet_fiber s))).congr ?_
    refine ae_of_all _ fun t => ?_
    dsimp only
    rw [Finset.sum_eq_single_of_mem (u t) (u.mem_range_self t)]
    · exact indicator_of_mem (show t ∈ u ⁻¹' {u t} from rfl) _
    intro s _ hs
    exact indicator_of_notMem (show t ∉ u ⁻¹' {s} from Ne.symm hs) _
  filter_upwards [hh] with t ht using ((continuous_eval ht φ).tendsto t).comp
    (hi.tendsto_approx t)

private def supCLM {n : ℕ∞} :
    𝓓^{n}((⊤ : Opens Point), ℝ) →L[ℝ] (Point →ᵇ ℝ) :=
  TestFunction.toBoundedContinuousFunctionCLM ℝ

private def size (φ : PlaneTestTwo) : ℝ :=
  max ‖supCLM φ‖ (max ‖supCLM (dx φ)‖ ‖supCLM (dxx φ)‖)

private theorem continuous_size : Continuous size :=
  supCLM.continuous.norm.max (((supCLM.comp dx).continuous.norm).max
    ((supCLM.comp dxx).continuous.norm))

private theorem fixed_support (σ B R : ℝ) :
    ∃ C : ℝ, ∀ φ : PlaneTestTwo, (∀ p ∈ tsupport φ, ‖p‖ ≤ R) →
      (∀ t, t ∉ Icc (-R) R → φ.slice t = 0) ∧
      ∀ D, SpatialTested D σ B → ∀ t, ‖D (φ.slice t)‖ ≤ C * size φ := by
  obtain ⟨C,_,hb⟩ := compact_bound σ B R
  refine ⟨C,fun φ hs => ⟨fun t ht => ?_,fun D hD t => ?_⟩⟩
  · apply TestFunction.ext
    intro x
    exact image_eq_zero_of_notMem_tsupport (f := ⇑φ) (x := (t,x))
      (fun h => ht (abs_le.mp ((le_max_left ‖t‖ ‖x‖).trans (hs _ h))))
  have h₀ (p : Point) : |φ p| ≤ size φ :=
    ((supCLM φ).norm_coe_le_norm p).trans (le_max_left ..)
  by_cases hp : 0 < size φ
  · rw [norm_eq_abs]
    refine hb _ hD (φ.slice t) (fun x hx => (le_max_right ‖t‖ ‖x‖).trans
      (hs (t,x) (subset_tsupport _ hx))) _ hp ?_
    intro x
    rw [← dx_apply,← dxx_apply]
    exact ⟨h₀ _,((supCLM (dx φ)).norm_coe_le_norm _).trans ((le_max_left ..).trans
      (le_max_right ..)), ((supCLM (dxx φ)).norm_coe_le_norm _).trans
      ((le_max_right ..).trans (le_max_right ..))⟩
  have hz : φ.slice t = 0 := TestFunction.ext fun x =>
    abs_nonpos_iff.mp ((h₀ (t,x)).trans (le_of_not_gt hp))
  have hsize := le_antisymm (le_of_not_gt hp) ((abs_nonneg _).trans (h₀ 0))
  simp [hz,hsize]

/-- A continuous spatial representative gives its regular distribution. -/
def ofField (u : Field) (t : ℝ) : SpatialDistributionTwo :=
  Distribution.ofFun ⊤ (u t) volume 2

theorem ofField_apply {u : Field} (hu : ∀ t, Continuous (u t))
    (t : ℝ) (ψ : SpatialTestTwo) : ofField u t ψ = ∫ x, u t x * ψ x := by
  rw [ofField,Distribution.ofFun_apply ((hu t).locallyIntegrable.locallyIntegrableOn _)]
  simp only [smul_eq_mul,mul_comm]

theorem pair_ofField {u : Field} (hu : ∀ t, Continuous (u t)) (φ : PlaneTestTwo) :
    pair (ofField u) φ = ∫ t, ∫ x, u t x * φ (t,x) := by
  simp_rw [pair,ofField_apply hu]
  rfl

theorem slicing_field {u : Field} (hu : ∀ t, Continuous (u t))
    (φ : PlaneTestTwo) (hφ : UnitTest (fun t x => φ (t,x))) (hd : 0 < δ) (s y : ℝ) :
    testPair u (fun t x => φ (t,x)) δ s y =
      ∫ r in Icc (-1 : ℝ) 1, spatialPair (u (s+δ^2*r)) (fun x => φ (r,x)) δ y := by
  have he := slicing (ofField u) φ hφ hd s y
  simp_rw [pair_ofField hu,ofField_apply hu] at he
  exact he

/-- Transferring an almost-everywhere bound to the C² plane distribution
works at the endpoint as well as for the open range of exponents. -/
theorem testedTwo_of_field {u : Field} {D : PlaneDistributionTwo}
    (hu : ∀ t, Continuous (u t))
    (hh : ∀ᵐ t : ℝ, ∀ φ : ℝ → ℝ, UnitSlice φ → ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∀ y, |spatialPair (u t) φ δ y| ≤ B * δ ^ σ)
    (he : ∀ φ : PlaneTestTwo, D φ = ∫ t, ∫ x, u t x * φ (t,x)) : TestedTwo D σ (2 * B) := by
  have hb : ∀ᵐ t : ℝ, SpatialTested (ofField u t) σ B := by
    filter_upwards [hh] with t ht φ hφ δ hd hd' y
    rw [ofField_apply hu]
    exact ht φ hφ δ hd hd' y
  intro φ hφ δ hd hd' s y
  rw [he,← pair_ofField hu]
  simpa only [one_smul,mul_one] using weighted_le φ hφ hd hd' s y
    (hb.mono fun _ ht _ => ht) (w := fun _ => 1) (A := 1) (fun _ _ => le_of_eq abs_one)

variable (hm : ∀ ψ : SpatialTestTwo, AEStronglyMeasurable (fun t => h t ψ))
  (hh : ∀ᵐ t : ℝ, SpatialTested (h t) σ B)
include hm hh

/-- All the plane pairings here integrate genuine L¹ functions in time. -/
theorem integrable_slice (φ : PlaneTestTwo) : Integrable (fun t => h t (φ.slice t)) := by
  obtain ⟨R,hR⟩ := φ.hasCompactSupport.isCompact.isBounded.exists_norm_le
  obtain ⟨C,hb⟩ := fixed_support σ B R
  obtain ⟨hz,hb'⟩ := hb φ hR
  have hi : IntegrableOn (fun t => h t (φ.slice t)) (Icc (-R) R) :=
    IntegrableOn.of_bound isCompact_Icc.measure_lt_top (measurable_slice hm hh φ).restrict
      (C * size φ) (ae_restrict_of_ae (hh.mono fun t ht => hb' _ ht t))
  exact hi.integrable_of_forall_notMem_eq_zero fun t ht => by rw [hz t ht,map_zero]

theorem integrable_rescaled (φ : PlaneTestTwo) (hφ : UnitTest (fun t x => φ (t,x)))
    (hd : 0 < δ) (s y : ℝ) :
    Integrable (fun r => h (s+δ^2*r) ((hφ.slice r).rescaled hd y)) := by
  simp_rw [rescaled_slice φ hφ hd s y,map_smul,smul_eq_mul]
  exact (((integrable_slice hm hh (φ.rescaled hφ hd s y)).comp_add_left s).comp_smul
    (by positivity : δ^2 ≠ 0)).const_mul _

def linear : PlaneTestTwo →ₗ[ℝ] ℝ where
  toFun := pair h
  map_add' φ ψ := by
    have e (t : ℝ) : (φ+ψ).slice t = φ.slice t + ψ.slice t :=
      TestFunction.ext (fun _ => rfl)
    simp_rw [pair,e,map_add]
    exact integral_add (integrable_slice hm hh φ) (integrable_slice hm hh ψ)
  map_smul' c φ := by
    have e (t : ℝ) : (c • φ).slice t = c • φ.slice t := TestFunction.ext (fun _ => rfl)
    simp_rw [pair,e,map_smul]
    exact integral_smul _ _

theorem continuous_linear : Continuous (linear hm hh) := by
  rw [TestFunction.continuous_iff_continuous_comp]
  intro K hK
  obtain ⟨R,hR⟩ := K.isCompact.isBounded.exists_norm_le
  obtain ⟨C,hb⟩ := fixed_support σ B R
  let ι : 𝓓^{2}_{K}(Point, ℝ) →L[ℝ] PlaneTestTwo := TestFunction.ofSupportedInCLM ℝ hK
  apply continuous_of_tendsto_nhds_zero ((linear hm hh).comp ι.toLinearMap)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hs : Tendsto (fun φ => C * size (ι φ) * volume.real (Icc (-R) R)) (𝓝 0) (𝓝 0) := by
    simpa [size] using (((continuous_size.comp ι.continuous).const_mul C).mul_const
      (volume.real (Icc (-R) R))).tendsto 0
  refine squeeze_zero (fun _ => norm_nonneg _) ?_ hs
  intro φ
  obtain ⟨hz,hb'⟩ := hb (ι φ) (fun p hp => hR _ (φ.tsupport_subset hp))
  change ‖∫ t, h t ((ι φ).slice t)‖ ≤ _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc (-R) R)
    (fun t ht => by rw [hz t ht,map_zero])]
  exact norm_setIntegral_le_of_norm_le_const_ae isCompact_Icc.measure_lt_top
    (ae_restrict_of_ae (hh.mono fun t ht => hb' _ ht t))

/-- The order-two space-time distribution obtained by time integration. -/
def distribution : PlaneDistributionTwo :=
  (⟨linear hm hh,continuous_linear hm hh⟩ : PlaneTestTwo →L[ℝ] ℝ)

theorem distribution_apply (φ : PlaneTestTwo) :
    distribution hm hh φ = ∫ t, h t (φ.slice t) := rfl

/-- The order-two distribution has exactly the spatially normalized
slice formula, including when a test crosses an exceptional time. -/
theorem distribution_rescaled (φ : PlaneTestTwo) (hφ : UnitTest (fun t x => φ (t,x)))
    (hd : 0 < δ) (s y : ℝ) :
    distribution hm hh (φ.rescaled hφ hd s y) =
      ∫ r in Icc (-1 : ℝ) 1, h (s+δ^2*r) ((hφ.slice r).rescaled hd y) :=
  slicing h φ hφ hd s y

/-- Lemma 3.1, the continuous inclusion in the parabolic testing norm.
The estimate in fact holds for every σ for which the hypothesis is true. -/
theorem embedding : TestedTwo (distribution hm hh) σ (2 * B) := by
  intro φ hφ δ hd hd' s y
  change |pair h _| ≤ _
  simpa only [one_smul,mul_one] using weighted_le φ hφ hd hd' s y
    (hh.mono fun _ ht _ => ht) (w := fun _ => 1) (A := 1) (fun _ _ => le_of_eq abs_one)

/-- The time-dependent scalar multiplier defines a distribution, even
though it need not be twice differentiable in time. -/
theorem multiplier {Q : Field} (ha : 0 < α) (hq : ParabolicHolder Q α A) (s y : ℝ) :
    ∃ D : PlaneDistributionTwo,
      (∀ φ : PlaneTestTwo, D φ = ∫ t, (Q t y - Q s y) * h t (φ.slice t)) ∧
      ∀ φ : PlaneTestTwo, ∀ hφ : UnitTest (fun t x => φ (t,x)),
        ∀ δ : ℝ, ∀ hd : 0 < δ, δ ≤ 1 →
          |D (φ.rescaled hφ hd s y)| ≤ 2 * A * B * δ ^ (α+σ) := by
  let k (t : ℝ) := (Q t y - Q s y) • h t
  have hc : Continuous (fun t => Q t y) :=
    (Six.continuous_potential ha hq).comp (continuous_id.prodMk continuous_const)
  have hk (ψ : SpatialTestTwo) : AEStronglyMeasurable (fun t => k t ψ) :=
    (hc.sub continuous_const).aestronglyMeasurable.mul (hm ψ)
  have hb : ∀ᵐ t : ℝ, SpatialTested (k t) σ (2 * A * B) := by
    filter_upwards [hh] with t ht φ hφ δ hd hd' x
    have hu : |Q t y - Q s y| ≤ 2 * A :=
      (abs_sub ..).trans ((add_le_add (hq.bound _ _) (hq.bound _ _)).trans_eq (two_mul _).symm)
    change |(Q t y - Q s y) * h t _| ≤ _
    rw [abs_mul,mul_assoc (2*A)]
    exact mul_le_mul hu (ht _ hφ δ hd hd' x) (abs_nonneg _) ((abs_nonneg _).trans hu)
  exact ⟨distribution hk hb,fun _ => rfl,fun φ hφ δ hd hd' =>
    (uniform hh ha.le hq φ hφ hd hd' s y).2⟩

/-- Restricting order-two tests recovers the smooth test space used
for the model's driver column. -/
theorem embedding_smooth :
    ∃ D : PlaneDistribution, (∀ φ : PlaneTest, D φ = distribution hm hh (PlaneTestTwo.ofSmooth φ)) ∧
      Tested (fun _ => D) σ (2 * B) := by
  let D : PlaneDistribution :=
    (show PlaneTestTwo →L[ℝ] ℝ from distribution hm hh).comp PlaneTestTwo.ofSmooth
  refine ⟨D,fun _ => rfl,fun φ hφ δ hd hd' z => ?_⟩
  let ψ := PlaneTestTwo.ofSmooth φ
  have he : ⇑ψ = ⇑φ := PlaneTestTwo.ofSmooth_apply _
  have hψ : UnitTest (fun t x => ψ (t,x)) := by rw [he]; exact hφ
  have hr : ψ.rescaled hψ hd z.1 z.2 = PlaneTestTwo.ofSmooth (φ.rescaled hφ hd z.1 z.2) := by
    apply TestFunction.ext
    intro w
    rw [PlaneTestTwo.ofSmooth_apply]
    change scaledTest (fun t x => ψ (t,x)) δ z.1 z.2 w.1 w.2 = _
    rw [he]
    rfl
  have hb := embedding hm hh ψ hψ δ hd hd' z.1 z.2
  rw [hr] at hb
  exact hb

omit hm hh in
/-- Extension by zero on an arbitrary measurable time set, in particular
an enlarged strip. This uses no measurability or bounds outside the set. -/
theorem local_embedding {I : Set ℝ} (hI : MeasurableSet I) (hB : 0 ≤ B)
    (hm : ∀ ψ : SpatialTestTwo, AEStronglyMeasurable (fun t => h t ψ) (volume.restrict I))
    (hh : ∀ᵐ t ∂volume.restrict I, SpatialTested (h t) σ B) :
    ∃ D : PlaneDistributionTwo, TestedTwo D σ (2 * B) ∧
      ∀ φ : PlaneTestTwo, IntegrableOn (fun t => h t (φ.slice t)) I ∧
        D φ = ∫ t in I, h t (φ.slice t) := by
  let k := I.indicator h
  have he (ψ : ℝ → SpatialTestTwo) :
      (fun t => k t (ψ t)) = I.indicator (fun t => h t (ψ t)) := by
    funext t
    by_cases ht : t ∈ I <;> simp [k,ht]
  have hk (ψ : SpatialTestTwo) : AEStronglyMeasurable (fun t => k t ψ) := by
    rw [he (fun _ => ψ)]
    exact (aestronglyMeasurable_indicator_iff hI).mpr (hm ψ)
  have hb : ∀ᵐ t : ℝ, SpatialTested (k t) σ B := by
    filter_upwards [(ae_restrict_iff' hI).mp hh] with t ht
    by_cases hu : t ∈ I
    · simpa only [k,indicator_of_mem hu] using ht hu
    intro ψ hψ δ hd _ y
    simp only [k,indicator_of_notMem hu,zero_apply,abs_zero]
    positivity
  refine ⟨distribution hk hb,embedding hk hb,fun φ => ?_⟩
  have hi := integrable_slice hk hb φ
  rw [he] at hi
  refine ⟨(integrable_indicator_iff hI).mp hi,?_⟩
  rw [distribution_apply,he,integral_indicator hI]

end TimeSlicing
end GPAM
