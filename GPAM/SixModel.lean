module

public import GPAM.AdjustedSeed
import Mathlib.Tactic.Module

/-!
# The two three-dimensional sectors

Both sectors use the same coefficient space and the same change of base point.
Columns are ordered as 1, X, IΞ on the solution side and Ξ, XΞ, (IΞ)Ξ on the
forcing side. The solution realisation is the first component after transport.
We estimate it both pointwise and in the test-function topology used for the
forcing sector.
-/

@[expose] public section
noncomputable section

open Real Filter Set Topology MeasureTheory
namespace GPAM.Six
open Negative

/-- Removing the final noise increases the degree by β. -/
def positiveDegree (β : ℝ) (i : Basis) : ℝ :=
  degree β i - degree β .driver

theorem positiveDegree_eq (β : ℝ) (i : Basis) :
    positiveDegree β i = degree β i + β := by
  simp [positiveDegree, degree]

theorem positiveDegree_values (β : ℝ) :
    positiveDegree β .driver = 0 ∧ positiveDegree β .space = 1 ∧
    positiveDegree β .product = 2 - β := by
  simp [positiveDegree, degree]
  ring

theorem degree_gap (β : ℝ) (i j : Basis) :
    positiveDegree β i - positiveDegree β j = degree β i - degree β j := by
  simp [positiveDegree]

/-- Π on the solution sector, evaluated on the spatial cover. -/
def evaluate (d : Data) (z : Point) : Negative.Vector →ₗ[ℝ] (Point → ℝ) where
  toFun v w := (translate d.Q w z v).1
  map_add' v u := by ext w; simp
  map_smul' a v := by ext w; simp

theorem evaluate_columns (d : Data) (z w : Point) :
    evaluate d z (unit .driver) w = 1 ∧
    evaluate d z (unit .space) w = w.2 - z.2 ∧
    evaluate d z (unit .product) w = d.Q w.1 w.2 - d.Q z.1 z.2 := by
  simp [evaluate, unit, translate]

theorem evaluate_column (d : Data) (z w : Point) (i : Basis) :
    evaluate d z (unit i) w = (unit i).1 + entry d.Q w z i := by
  change (translate _ _ _ _).1 = _
  rw [column]
  simp [unit]

/-- Both solutions and forcings transform under the same shear. -/
theorem consistency (d : Data) (w z : Point) (v : Negative.Vector) :
    evaluate d w (translate d.Q w z v) = evaluate d z v ∧
    realise d w (translate d.Q w z v) = realise d z v := by
  refine ⟨?_, Negative.consistency ..⟩
  ext x
  exact congrArg Prod.fst (translate_trans d.Q x w z v)

/-- Positive columns as distributions, for the same test seminorms as Ξ. -/
def positive (d : Data) (z : Point) (v : Negative.Vector) : PlaneDistribution :=
  inducedDistribution (Function.curry (evaluate d z v))

theorem positive_consistency (d : Data) (w z : Point) (v : Negative.Vector) :
    positive d w (translate d.Q w z v) = positive d z v := by
  rw [positive, positive, (consistency d w z v).1]

theorem continuous_potential {Q : Negative.Field} {a C : ℝ}
    (ha : 0 < a) (hQ : ParabolicHolder Q a C) : Continuous Q.uncurry := by
  refine continuous_iff_continuousAt.mpr fun z => ?_
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hc : Continuous (fun w : Point => C * parabolicDist w.1 w.2 z.1 z.2 ^ a) := by
    unfold parabolicDist
    exact continuous_const.mul (Continuous.rpow_const (by fun_prop) (fun _ => .inr ha.le))
  have hz : Tendsto (fun w : Point => C * parabolicDist w.1 w.2 z.1 z.2 ^ a)
      (𝓝 z) (𝓝 0) := by
    simpa [parabolicDist, Real.zero_rpow ha.ne'] using hc.tendsto z
  exact squeeze_zero (fun _ => norm_nonneg _) (fun w => hQ.holder w.1 w.2 z.1 z.2) hz

theorem evaluate_continuous {d : Data} (h : Continuous d.Q.uncurry) (z : Point)
    (v : Negative.Vector) : Continuous (evaluate d z v) :=
  (continuous_const.add ((continuous_snd.sub continuous_const).mul continuous_const)).add
    ((h.sub continuous_const).mul continuous_const)

theorem positive_linear {d : Data} (h : Continuous d.Q.uncurry) (z : Point)
    (a : ℝ) (u v : Negative.Vector) :
    positive d z (a • u + v) = a • positive d z u + positive d z v := by
  simp only [positive, map_add, map_smul]
  have ha : Continuous (a • Function.curry (evaluate d z u)).uncurry :=
    (evaluate_continuous h z u).const_smul a
  have hv : Continuous (Function.curry (evaluate d z v)).uncurry := evaluate_continuous h z v
  exact (inducedDistribution_add ha hv).trans (by rw [inducedDistribution_smul])

theorem negative_linear (d : Data) (z : Point) (a : ℝ) (u v : Negative.Vector) :
    realise d z (a • u + v) = a • realise d z u + realise d z v := by
  simp only [realise, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  module

private theorem integral_box {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℝ → E} {a r B : ℝ} (hr : 0 ≤ r)
    (hz : ∀ x, x ∉ Icc (a - r) (a + r) → u x = 0)
    (hb : ∀ x ∈ Icc (a - r) (a + r), ‖u x‖ ≤ B) :
    ‖∫ x, u x‖ ≤ 2 * r * B := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  have hn : ∀ x ∈ Icc (a - r) (a + r), ‖u x‖ ≤ B := hb
  refine (norm_setIntegral_le_of_norm_le_const isCompact_Icc.measure_lt_top hn).trans_eq ?_
  rw [Real.volume_real_Icc_of_le (by linarith : a - r ≤ a + r)]
  ring

/-- Pass from pointwise bounds on parabolic boxes to unit tests. -/
theorem norm_test_box {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → ℝ → E} {φ : Negative.Field} {δ s y B : ℝ}
    (hφ : UnitTest φ) (hδ : 0 < δ) (hB : 0 ≤ B)
    (hg : ∀ t x, parabolicDist t x s y ≤ 2 * δ → ‖g t x‖ ≤ B) :
    ‖∫ t, ∫ x, scaledTest φ δ s y t x • g t x‖ ≤ 4 * B := by
  rw [show 4 * B = 2 * δ ^ 2 * (2 * δ * (B * (δ ^ 3)⁻¹)) by field_simp; ring]
  apply integral_box (a := s) (sq_nonneg δ)
  · intro t ht
    simp [hφ.scaledTest_time_zero hδ ht]
  intro t ht
  apply integral_box (a := y) hδ.le
  · intro x hx
    rw [hφ.scaledTest_space_zero hδ hx, zero_smul]
  intro x hx
  have ht' : √|t - s| ≤ δ :=
    (Real.sqrt_le_iff.mpr ⟨hδ.le, abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩)
  have hx' : |x - y| ≤ δ := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hψ : |scaledTest φ δ s y t x| ≤ (δ ^ 3)⁻¹ := by
    rw [scaledTest, testSlice, abs_mul, abs_of_pos (by positivity : 0 < (δ ^ 3)⁻¹)]
    exact mul_le_of_le_one_right (by positivity) ((hφ.slice _).bound _)
  rw [norm_smul,Real.norm_eq_abs,mul_comm]
  exact mul_le_mul (hg t x (by unfold parabolicDist; linarith)) hψ (abs_nonneg _) hB

private theorem test_box {g φ : Negative.Field} {δ s y B : ℝ}
    (hφ : UnitTest φ) (hδ : 0 < δ) (hB : 0 ≤ B)
    (hg : ∀ t x, parabolicDist t x s y ≤ 2 * δ → |g t x| ≤ B) :
    |testPair g φ δ s y| ≤ 4 * B := by
  simpa only [testPair, smul_eq_mul, mul_comm, Real.norm_eq_abs] using
    norm_test_box (g := g) hφ hδ hB hg

theorem tested_of_pointwise {g : Point → Point → ℝ} {a C : ℝ} (ha : 0 ≤ a) (hC : 0 ≤ C)
    (hc : ∀ z, Continuous (g z))
    (hb : ∀ z w : Point, |g z w| ≤ C * parabolicDist w.1 w.2 z.1 z.2 ^ a) :
    Tested (fun z => inducedDistribution (Function.curry (g z))) a (4 * 2 ^ a * C) := by
  intro φ hφ δ hδ _ z
  have hc' : Continuous (Function.curry (g z)).uncurry := hc z
  rw [PlaneTest.induced_rescaled hc']
  refine (test_box hφ hδ (show 0 ≤ C * (2 * δ) ^ a by positivity) ?_).trans_eq ?_
  · intro t x htx
    exact (hb z (t,x)).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (parabolicDist_nonneg ..) htx ha) hC)
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hδ.le]
  ring

theorem positiveDegree_nonneg {β : ℝ} (hb : β < 2) (i : Basis) :
    0 ≤ positiveDegree β i := by
  cases i <;> simp only [positiveDegree, degree] <;> linarith

theorem pointwise_bound {β C : ℝ} {d : Data} (h : ParabolicHolder d.Q (2 - β) C)
    (i : Basis) (z w : Point) :
    |evaluate d z (unit i) w| ≤ max 1 C *
      parabolicDist w.1 w.2 z.1 z.2 ^ positiveDegree β i := by
  cases i with
  | driver =>
    rw [(evaluate_columns d z w).1, (positiveDegree_values β).1, Real.rpow_zero, mul_one, abs_one]
    exact le_max_left ..
  | space | product =>
    rw [evaluate_column, show (unit _).1 = 0 by rfl, zero_add]
    exact entry_bound h w z _

theorem pointwise_error {β ε : ℝ} {d e : Data} (hε : 0 < ε)
    (h : ParabolicHolder (d.Q - e.Q) (2 - β) ε) (i : Basis) (z w : Point) :
    |evaluate d z (unit i) w - evaluate e z (unit i) w| ≤
      ε * parabolicDist w.1 w.2 z.1 z.2 ^ positiveDegree β i := by
  rw [evaluate_column, evaluate_column, add_sub_add_left_eq_sub]
  exact entry_error hε h w z i

theorem positive_bound {β C : ℝ} {d : Data} (hb : β < 2)
    (h : ParabolicHolder d.Q (2 - β) C) (i : Basis) :
    Tested (fun z => positive d z (unit i)) (positiveDegree β i)
      (4 * 2 ^ positiveDegree β i * max 1 C) :=
  tested_of_pointwise (positiveDegree_nonneg hb i) (by positivity)
    (fun z => evaluate_continuous (continuous_potential (by linarith) h) z (unit i))
    (pointwise_bound h i)

theorem positive_error {β ε : ℝ} {d e : Data} (hb : β < 2) (hε : 0 < ε)
    (h : ParabolicHolder (d.Q - e.Q) (2 - β) ε)
    (hd : Continuous d.Q.uncurry) (he : Continuous e.Q.uncurry) (i : Basis) :
    Tested (fun z => positive d z (unit i) - positive e z (unit i)) (positiveDegree β i)
      (4 * 2 ^ positiveDegree β i * ε) := by
  have hc (z : Point) := (evaluate_continuous hd z (unit i)).sub
    (evaluate_continuous he z (unit i))
  have hs (z : Point) :
      positive d z (unit i) - positive e z (unit i) =
      inducedDistribution (Function.curry (evaluate d z (unit i) - evaluate e z (unit i))) :=
    (inducedDistribution_sub (u := Function.curry (evaluate d z (unit i)))
      (v := Function.curry (evaluate e z (unit i))) (evaluate_continuous hd z (unit i))
      (evaluate_continuous he z (unit i))).symm
  simp_rw [hs]
  exact tested_of_pointwise (positiveDegree_nonneg hb i) hε.le hc (pointwise_error hε h i)

/-- Uniform convergence of bounded fields gives convergence in the compact
convergence topology of distributions on the plane. -/
theorem tendsto_distribution_zero {u : ℕ → Negative.Field} {C : ℝ}
    (hu : ∀ n, Continuous (u n).uncurry)
    (hC : 0 ≤ C) (hb : ∀ n t x, |u n t x| ≤ C)
    (he : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t x, |u n t x| ≤ ε) :
    Tendsto (fun n => inducedDistribution (u n)) atTop (𝓝 0) := by
  have bound (n : ℕ) {B : ℝ} (hB : 0 ≤ B) (h : ∀ t x, |u n t x| ≤ B) :
      TestBound (u n) 0 (4 * B) := by
    intro φ hφ δ hδ s y
    rw [Real.rpow_zero, mul_one]
    exact test_box hφ hδ hB (fun t x _ => h t x)
  have hp (φ : PlaneTest) : Tendsto (fun n => inducedDistribution (u n) φ) atTop (𝓝 0) := by
    by_cases hφ : φ = 0
    · simp [hφ]
    obtain ⟨δ,hδ,hs⟩ := φ.exists_radius
    have hδ₀ := zero_lt_one.trans_le hδ
    have hsize := PlaneTest.size_pos hφ
    have hm : 0 < δ ^ 5 * φ.size * 4 := by positivity
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [he _ (div_pos (half_pos hε) hm)] with n hn
    rw [dist_zero_right]
    refine (PlaneTest.induced_bound (hu n) (bound n (by positivity) hn) hδ φ hs).trans_lt ?_
    rw [Real.rpow_zero, mul_one, ← mul_assoc, mul_div_cancel₀ _ hm.ne']
    exact half_lt_self hε
  obtain ⟨d,hd⟩ := distributional_limit (U := fun n => inducedDistribution (u n))
    (fun φ => ⟨_, hp φ⟩) (by
      intro δ hδ
      refine ⟨δ ^ 5 * (4 * C * δ ^ (0 : ℝ)), fun φ hs n => ?_⟩
      exact (PlaneTest.induced_bound (hu n) (bound n hC (hb n)) hδ φ hs).trans_eq
        (mul_right_comm ..))
  have hz : d = 0 := by
    ext φ
    have hc : Continuous (fun d : PlaneDistribution => d φ) := continuous_eval_const _
    exact tendsto_nhds_unique ((hc.tendsto d).comp hd) (hp φ)
  rwa [hz] at hd

theorem tendsto_positive {β C B : ℝ} {D : ℕ → Data} {d : Data}
    (hb : β < 2) (hC : 0 < C) (hB : 0 < B)
    (hc : ∀ n, ParabolicHolder (D n).Q (2-β) C)
    (hd : ParabolicHolder d.Q (2-β) B)
    (he : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ParabolicHolder ((D n).Q - d.Q) (2-β) ε)
    (z : Point) (i : Basis) :
    Tendsto (fun n => positive (D n) z (unit i)) atTop (𝓝 (positive d z (unit i))) := by
  cases i with
  | driver | space =>
    refine tendsto_const_nhds.congr fun n => ?_
    unfold positive
    congr 2
    ext w
    simp [evaluate, translate, unit]
  | product =>
    let f (e : Data) := Function.curry (evaluate e z (unit .product))
    have hf (e : Data) (t x : ℝ) : f e t x = e.Q t x - e.Q z.1 z.2 :=
      (evaluate_columns e z (t,x)).2.2
    have hu (n : ℕ) : Continuous (f (D n)).uncurry :=
      evaluate_continuous (continuous_potential (by linarith) (hc n)) z _
    have hv : Continuous (f d).uncurry :=
      evaluate_continuous (continuous_potential (by linarith) hd) z _
    have hsub (n : ℕ) : positive (D n) z (unit .product) - positive d z (unit .product) =
        inducedDistribution (f (D n) - f d) := (inducedDistribution_sub (hu n) hv).symm
    rw [← tendsto_sub_nhds_zero_iff]
    simp_rw [hsub]
    apply tendsto_distribution_zero (u := fun n => f (D n) - f d) (fun n => (hu n).sub hv)
      (show 0 ≤ C + C + (B + B) by positivity)
    · intro n t x
      rw [Pi.sub_apply, Pi.sub_apply, hf, hf]
      exact (abs_sub ..).trans (add_le_add
        ((abs_sub ..).trans (add_le_add ((hc n).bound ..) ((hc n).bound ..)))
        ((abs_sub ..).trans (add_le_add (hd.bound ..) (hd.bound ..))))
    intro ε hε
    filter_upwards [he _ (half_pos hε)] with n hn t x
    rw [Pi.sub_apply, Pi.sub_apply, hf, hf, sub_sub_sub_comm]
    exact (abs_sub ..).trans ((add_le_add (hn.bound t x) (hn.bound z.1 z.2)).trans_eq
      (add_halves ε))

/-- Identities on the six explicit columns. Multiplication by Ξ is the identity
on the common coefficient space, so it commutes with the displayed action. -/
structure ModelIdentities (d : Data) : Prop where
  identity : ∀ z v, translate d.Q z z v = v
  composition : ∀ x w z v, translate d.Q x w (translate d.Q w z v) = translate d.Q x z v
  action : ∀ w z i, translate d.Q w z (unit i) = unit i + entry d.Q w z i • unit .driver
  positive_linear : ∀ z (a : ℝ) u v,
    positive d z (a • u + v) = a • positive d z u + positive d z v
  negative_linear : ∀ z (a : ℝ) u v, realise d z (a • u + v) = a • realise d z u + realise d z v
  coherence : ∀ w z v, positive d w (translate d.Q w z v) = positive d z v ∧
    realise d w (translate d.Q w z v) = realise d z v
  columns : ∀ z w, evaluate d z (unit .driver) w = 1 ∧
    evaluate d z (unit .space) w = w.2 - z.2 ∧
    evaluate d z (unit .product) w = d.Q w.1 w.2 - d.Q z.1 z.2

theorem identities (d : Data) (h : Continuous d.Q.uncurry) : ModelIdentities d :=
  ⟨translate_self d.Q, translate_trans d.Q, column d.Q, positive_linear h, negative_linear d,
    fun w z v => ⟨positive_consistency d w z v, Negative.consistency d w z v⟩,
    evaluate_columns d⟩

/-- Uniform model bounds and convergence on the two sectors. The tests,
centres, scales and pairs of points range over the whole space-time cover.
The same off-diagonal entries govern both sectors by `degree_gap`. -/
structure ModelConvergence (D : ℕ → Data) (d : Data) (β : ℝ) : Prop where
  negative : ConvergesTo D d β
  identities : ModelIdentities d
  approx_identities : ∀ n, ModelIdentities (D n)
  approx_potential : ∃ C : ℝ, 0 < C ∧ ∀ n, ParabolicHolder (D n).Q (2-β) C
  approx_testing : ∀ i, ∃ C : ℝ, 0 < C ∧ ∀ n,
    Tested (fun z => realise (D n) z (unit i)) (degree β i) C
  approx_positive_testing : ∀ i, ∃ C : ℝ, 0 < C ∧ ∀ n,
    Tested (fun z => positive (D n) z (unit i)) (positiveDegree β i) C
  approx_reexpansion : ∃ C : ℝ, 0 < C ∧ ∀ n w z i, |entry (D n).Q w z i| ≤
    C * parabolicDist w.1 w.2 z.1 z.2 ^ (degree β i - degree β .driver)
  positive_testing : ∀ i, ∃ C : ℝ, 0 < C ∧
    Tested (fun z => positive d z (unit i)) (positiveDegree β i) C
  positive_testing_error : ∀ i, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
    Tested (fun z => positive (D n) z (unit i) - positive d z (unit i)) (positiveDegree β i) ε
  positive_distributions : ∀ z i, Tendsto (fun n => positive (D n) z (unit i)) atTop
    (𝓝 (positive d z (unit i)))

namespace ModelConvergence

variable {D : ℕ → Data} {d : Data} {β : ℝ}

theorem of_negative (hb : β < 2) (h : ConvergesTo D d β)
    (hu : ∃ C : ℝ, 0 < C ∧ ∀ n, ParabolicHolder (D n).Q (2-β) C)
    (ht : ∀ i, ∃ C : ℝ, 0 < C ∧ ∀ n,
      Tested (fun z => realise (D n) z (unit i)) (degree β i) C) :
    ModelConvergence D d β := by
  obtain ⟨C,hC,hc⟩ := hu
  obtain ⟨B,hB,hd⟩ := h.integrated
  have ha : 0 < 2 - β := sub_pos.mpr hb
  have hc' (n : ℕ) := continuous_potential ha (hc n)
  have hd' := continuous_potential ha hd
  refine ⟨h, Six.identities d hd', fun n => Six.identities (D n) (hc' n), ⟨C,hC,hc⟩, ht, ?_,
    ⟨max 1 C, by positivity, fun n => entry_bound (hc n)⟩, ?_, ?_,
    tendsto_positive hb hC hB hc hd h.potential_converges⟩
  · intro i
    exact ⟨4 * 2 ^ positiveDegree β i * max 1 C, by positivity,
      fun n => positive_bound hb (hc n) i⟩
  · intro i
    exact ⟨4 * 2 ^ positiveDegree β i * max 1 B, by positivity, positive_bound hb hd i⟩
  intro i ε hε
  have hp : 0 < 4 * (2 : ℝ) ^ positiveDegree β i := by positivity
  filter_upwards [h.potential_converges _ (div_pos hε hp)] with n hn
  simpa only [mul_div_cancel₀ _ hp.ne'] using
    positive_error hb (div_pos hε hp) hn (hc' n) hd' i

end ModelConvergence

/-- The data of the counterexample give a convergent six-symbol model for
any prescribed smooth periodic heat remainder of bounded time support. -/
theorem model_convergence {F f c : ℝ → ℝ} {K : Negative.Field} (h : RealBump F f c)
    (hK : BandKernel K) (T : ℝ) {β : ℝ} (hb : 1 < β) (hb' : β < 4/3) :
    ModelConvergence (adjustedTruncation F f c K T) (adjustedLimit F f c K T) β := by
  apply ModelConvergence.of_negative (by linarith : β < 2) (adjusted_convergence h hK T hb hb')
  · obtain ⟨B,hB,hb₁⟩ := h.adjustedPotential_bounds hK
    obtain ⟨A,hA,hb₂⟩ := h.holder_Q hb hb' hB
    exact ⟨A,hA,fun n => hb₂ T n _ (hb₁ T n).1 (hb₁ T n).2⟩
  intro i
  cases i with
  | driver =>
    obtain ⟨C,hC,hb₁⟩ := field_bound h hb hb' .driver
    refine ⟨C,hC,fun n => ?_⟩
    simpa [realise, unit, adjustedTruncation, field] using tested_of_bound (hb₁ T n)
  | space =>
    obtain ⟨C,hC,hb₁⟩ := field_bound h hb hb' .space
    refine ⟨C,hC,fun n => ?_⟩
    simpa [realise, unit, adjustedTruncation, field, h.coordinate_distribution] using
      tested_of_bound (hb₁ T n)
  | product =>
    obtain ⟨C,hC,hb₁⟩ := h.adjusted_second_bound hK hb hb'
    refine ⟨C,hC,fun n => ?_⟩
    simp_rw [adjusted_realise h hK]
    exact tested_of_bound (hb₁ T n)

end GPAM.Six
