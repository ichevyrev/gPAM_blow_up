module

public import GPAM.EntireCutoff
public import Mathlib.Analysis.Distribution.TemperedDistribution

/-!
# Extension from compact tests to tempered distributions

A seventh-order polynomial growth rate in the support radius suffices
for all the columns used here. On a Schwartz function the differences
between consecutive cutoff pairings are then summably small.
-/

@[expose] public section
noncomputable section

open Set Filter Topology Real SchwartzMap
open scoped ContDiff

namespace GPAM.Schwartz

/-- Sufficient compact-test estimate. The order seven refers to growth
in the radius. The test seminorm uses at most two spatial derivatives. -/
def Growth (U : PlaneDistribution) : Prop :=
  ∃ A : ℝ, 0 ≤ A ∧ ∀ R : ℝ, 1 ≤ R → ∀ φ : PlaneTest,
    (∀ p ∈ tsupport φ, ‖p‖ ≤ R) → ‖U φ‖ ≤ A * R^7 * φ.size

def embed (φ : PlaneTest) : Test := φ.hasCompactSupport.toSchwartzMap φ.contDiff

/-- Agreement on every compact test with a Mathlib tempered distribution
on the cover, after the canonical inclusion of real tests into complex ones. -/
def Tempered (U : PlaneDistribution) : Prop :=
  ∃ V : 𝓢'(XY, ℂ), ∀ φ : PlaneTest, V (postcompCLM Complex.ofRealCLM (embed φ)) = U φ

variable {U : PlaneDistribution} {A : ℝ}

theorem cut_add (n : ℕ) (f g : Test) : cut n (f + g) = cut n f + cut n g :=
  TestFunction.ext (fun p => by simp only [add_apply,cut_apply,mul_add])

theorem cut_smul (n : ℕ) (a : ℝ) (f : Test) : cut n (a • f) = a • cut n f :=
  TestFunction.ext (fun p => by simp only [smul_apply,cut_apply,smul_eq_mul,mul_left_comm])

theorem cut_embed (φ : PlaneTest) : ∀ᶠ n in atTop, cut n (embed φ) = φ := by
  obtain ⟨R,_,hR⟩ := φ.exists_radius
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).eventually
    (eventually_ge_atTop R)] with n hn
  apply TestFunction.ext
  intro p
  by_cases hp : p ∈ tsupport φ
  · exact cut_one n _ ((hR p hp).trans hn)
  rw [cut_apply, show embed φ p = φ p from rfl, image_eq_zero_of_notMem_tsupport hp,mul_zero]

def bound (A : ℝ) (f : Test) := A * 4^7 * (4 * ringBump.size * gauge 8 f)

theorem geometric (hA : 0 ≤ A) (h : ∀ R : ℝ, 1 ≤ R → ∀ φ : PlaneTest,
    (∀ p ∈ tsupport φ, ‖p‖ ≤ R) → ‖U φ‖ ≤ A * R^7 * φ.size) (f : Test) (n : ℕ) :
    dist (U (cut n f)) (U (cut (n+1) f)) ≤ bound A f * (1/2)^n := by
  rw [dist_comm,dist_eq_norm,← map_sub]
  have hp : (1:ℝ) ≤ 2^n := one_le_pow₀ (by norm_num)
  refine (h (4 * 2^n) (by linarith) _ (fun p hp => (cut_sub_support n f p hp).2)).trans
    ((mul_le_mul_of_nonneg_left (cut_sub_size n f) (by positivity)).trans_eq ?_)
  rw [one_div,inv_pow]
  unfold bound
  field_simp

theorem Growth.limit (h : Growth U) (f : Test) :
    Tendsto (fun n => U (cut n f)) atTop (𝓝 (limUnder atTop (fun n => U (cut n f)))) := by
  obtain ⟨A,hA,h⟩ := h
  exact tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric (1/2) _ (by norm_num) (geometric hA h f)))

def extension (h : Growth U) : Test →ₗ[ℝ] ℝ where
  toFun f := limUnder atTop (fun n => U (cut n f))
  map_add' f g := tendsto_nhds_unique (h.limit (f+g)) (((h.limit f).add (h.limit g)).congr
    (fun n => by rw [cut_add,map_add]))
  map_smul' a f := tendsto_nhds_unique (h.limit (a • f)) (((h.limit f).const_smul a).congr
    (fun n => by rw [cut_smul,map_smul]))

theorem Growth.continuous (h : Growth U) : Continuous (extension h) := by
  obtain ⟨A,hA,ha⟩ := (show Growth U from h)
  apply continuous_of_tendsto_nhds_zero (extension h)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  let B (f : Test) := A * 2^7 * (4 * bump.size * gauge 0 f) + bound A f / (1-1/2)
  have hc : Continuous B := by
    unfold B bound
    exact (continuous_const.mul (continuous_const.mul (gauge_continuous 0))).add
      ((continuous_const.mul (continuous_const.mul (gauge_continuous 8))).div_const _)
  have hb : Tendsto B (𝓝 0) (𝓝 0) := by simpa [B,bound] using hc.tendsto 0
  refine squeeze_zero (fun _ => norm_nonneg _) ?_ hb
  intro f
  refine (norm_le_norm_add_norm_sub (U (cut 0 f)) (extension h f)).trans (add_le_add ?_ ?_)
  · exact (ha 2 (by norm_num) _ (cut_support f)).trans
      (mul_le_mul_of_nonneg_left (cut_size f) (by positivity))
  · have hh := dist_le_of_le_geometric_of_tendsto (1/2) _ (by norm_num)
      (geometric hA ha f) (h.limit f) 0
    rw [dist_eq_norm,pow_zero,mul_one] at hh
    exact hh

theorem Growth.extends (h : Growth U) :
    ∃ V : Test →L[ℝ] ℝ, ∀ φ : PlaneTest, V (embed φ) = U φ := by
  refine ⟨⟨extension h,h.continuous⟩,fun φ => ?_⟩
  exact tendsto_nhds_unique (h.limit (embed φ)) (tendsto_const_nhds.congr'
    ((cut_embed φ).mono (fun n hn => congrArg (fun x => U x) hn.symm)))

theorem Growth.tempered (h : Growth U) : Tempered U := by
  obtain ⟨V,hV⟩ := h.extends
  let L : StrongDual ℝ 𝓢(XY, ℂ) := V.comp (postcompCLM Complex.reCLM)
  refine ⟨ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) _ _
    (StrongDual.extendRCLike L),fun φ => ?_⟩
  let f := postcompCLM Complex.ofRealCLM (embed φ)
  have he : postcompCLM Complex.reCLM f = embed φ := by
    ext x
    exact Complex.ofReal_re _
  have hz : postcompCLM Complex.reCLM (Complex.I • f) = 0 := by
    ext x
    change (Complex.I * ((embed φ x : ℝ) : ℂ)).re = 0
    simp
  change (V (postcompCLM Complex.reCLM f) : ℂ) -
    Complex.I * (V (postcompCLM Complex.reCLM (Complex.I • f)) : ℂ) = _
  rw [he,hz,map_zero,hV]
  simp

end GPAM.Schwartz
