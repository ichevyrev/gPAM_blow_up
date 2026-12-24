module

public import GPAM.EntirePast
public import GPAM.EntireSchwartz

/-!
# Polynomial compact-test bounds on the cover

The driver and the uncentred product are controlled directly by the
global test estimates for the truncations. This avoids any assumption
about an abstract embedding of periodic distributions into Schwartz duals.
-/

@[expose] public section
noncomputable section

open Set Filter Topology MeasureTheory Real
namespace GPAM.Schwartz
open Negative Six

variable {U V : PlaneDistribution} {A B C : ℝ} {D : ℕ → PlaneDistribution}

theorem Growth.add (h : Growth U) (k : Growth V) : Growth (U + V) := by
  obtain ⟨A,hA,h⟩ := h
  obtain ⟨B,hB,k⟩ := k
  refine ⟨A+B,add_nonneg hA hB,fun R hR φ hs => ?_⟩
  exact ((norm_add_le (U φ) (V φ)).trans (add_le_add (h R hR φ hs) (k R hR φ hs))).trans_eq
    (by ring)

theorem Growth.sub (h : Growth U) (k : Growth V) : Growth (U - V) := by
  obtain ⟨A,hA,h⟩ := h
  obtain ⟨B,hB,k⟩ := k
  refine ⟨A+B,add_nonneg hA hB,fun R hR φ hs => ?_⟩
  exact ((norm_sub_le (U φ) (V φ)).trans (add_le_add (h R hR φ hs) (k R hR φ hs))).trans_eq
    (by ring)

theorem Growth.smul (h : Growth U) (a : ℝ) : Growth (a • U) := by
  obtain ⟨A,hA,h⟩ := h
  refine ⟨‖a‖*A,by positivity,fun R hR φ hs => ?_⟩
  change ‖a • U φ‖ ≤ _
  rw [norm_smul]
  exact (mul_le_mul_of_nonneg_left (h R hR φ hs) (norm_nonneg _)).trans_eq (by ring)

theorem Growth.of_tendsto (h : Tendsto D atTop (𝓝 U)) (hA : 0 ≤ A)
    (hb : ∀ R : ℝ, 1 ≤ R → ∀ φ : PlaneTest,
      (∀ p ∈ tsupport φ, ‖p‖ ≤ R) → ∀ n, ‖D n φ‖ ≤ A * R^7 * φ.size) : Growth U := by
  refine ⟨A,hA,fun R hR φ hs => ?_⟩
  have hc : Continuous (fun V : PlaneDistribution => V φ) := continuous_eval_const _
  exact le_of_tendsto ((hc.tendsto _).comp h).norm (.of_forall (hb R hR φ hs))

theorem testBound_growth {u : Field} {a R : ℝ} (hu : Continuous u.uncurry)
    (ht : TestBound u a C) (ha : a ≤ 0) (hC : 0 ≤ C) (hR : 1 ≤ R)
    (φ : PlaneTest) (hs : ∀ p ∈ tsupport φ, ‖p‖ ≤ R) :
    ‖inducedDistribution u φ‖ ≤ C * R^7 * φ.size := by
  have hφ := φ.size_nonneg
  have hh := Real.rpow_le_one_of_one_le_of_nonpos hR ha
  have h₀ : 0 ≤ R := zero_le_one.trans hR
  refine (φ.induced_bound hu ht hR hs).trans ?_
  calc
    _ ≤ R^7 * φ.size * (C * 1) := by
      gcongr
      decide
    _ = _ := by ring

theorem coordinate_growth {u : Field} {a R : ℝ} (hu : Continuous u.uncurry)
    (ht : TestBound u a C) (ha : a ≤ 0) (hC : 0 ≤ C) (hR : 1 ≤ R)
    (φ : PlaneTest) (hs : ∀ p ∈ tsupport φ, ‖p‖ ≤ R) :
    ‖inducedDistribution (coordinate u 0 0) φ‖ ≤ 8*C * R^7 * φ.size := by
  by_cases hφ : φ = 0
  · simp [hφ]
  have hd := zero_lt_one.trans_le hR
  have hp := PlaneTest.size_pos hφ
  have hf := PlaneTest.unit_normalized hφ hR hs
  rw [PlaneTest.induced_normalized (coordinate_continuous hu _ _) hφ hR,
    coordinate_pair _ _ hd, Real.norm_eq_abs, abs_mul,
    abs_of_pos (by positivity : 0 < R^5 * φ.size), abs_mul, abs_of_pos (by positivity : 0 < 8 * R)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (ht _ hf.weighted _ hd 0 0) (by positivity)) (by positivity)).trans ?_
  have hh := Real.rpow_le_one_of_one_le_of_nonpos hR ha
  calc
    _ ≤ R^5 * φ.size * (8*R * (C*1)) := by gcongr
    _ = 8*C * R^6 * φ.size := by ring
    _ ≤ _ := by gcongr; decide

variable {F f c : ℝ → ℝ} {K : Field}

theorem product_growth (h : RealBump F f c) (hK : Remainder K) (hk : BoundedPartials K)
    (T : ℝ) : Growth (adjustedLimit F f c K T).product := by
  obtain ⟨C,hC,hc⟩ := h.truncation_bounds (p := 5/4) (by norm_num) (by norm_num)
  obtain ⟨B,hB,hb⟩ := hK.correction_bounds hk h
  refine Growth.of_tendsto (truncation_tendsto_product h hK T)
    (show 0 ≤ C + 4*B*C by positivity) ?_
  intro R hR φ hs n
  let Y := adjustedPotential F f K n T - truncPotential F n T
  have hu := (h.smooth_truncNoise n T).continuous
  have hv : Continuous (Y * truncNoise f n T).uncurry := (hb T n).1.continuous.mul hu
  have ha := testBound_growth (h.smooth_truncZ n T).continuous (hc T n).2
    (by norm_num) hC.le hR φ hs
  have hd := PlaneTest.induced_mul_bound hu (hc T n).1 (hb T n).1 (hb T n).2 hB hR φ hs
  change ‖inducedDistribution (adjustedProduct F f c K n T) φ‖ ≤ _
  rw [adjustedProduct_eq h,inducedDistribution_add (h.smooth_truncZ n T).continuous hv,
    add_mul,add_mul]
  refine (norm_add_le _ _).trans (add_le_add ha (hd.trans ?_))
  have hs' := φ.size_nonneg
  have h₀ : 0 ≤ R := zero_le_one.trans hR
  have hh := Real.rpow_le_one_of_one_le_of_nonpos hR (by norm_num : -(5/4:ℝ) ≤ 0)
  calc
    _ ≤ R^5 * (4*R^2*B) * (C*1) * φ.size := by gcongr
    _ = _ := by ring

theorem noise_growth (h : RealBump F f c) (T : ℝ) :
    Growth (noiseDistribution f T) ∧ Growth (xNoiseLimit f T) := by
  obtain ⟨C,hC,hc⟩ := h.truncation_bounds (p := 5/4) (by norm_num) (by norm_num)
  exact ⟨Growth.of_tendsto (h.tendsto_distributions T).1 hC.le (fun _ hR φ hs n =>
    testBound_growth (h.smooth_truncNoise n T).continuous (hc T n).1
      (by norm_num) hC.le hR φ hs),
    Growth.of_tendsto (h.tendsto_xNoise T) (show 0 ≤ 8*C by positivity) (fun _ hR φ hs n =>
    coordinate_growth (h.smooth_truncNoise n T).continuous (hc T n).1
      (by norm_num) hC.le hR φ hs)⟩

theorem forcing_growth {d : Data} (hξ : Growth d.noise) (hx : Growth d.spatial)
    (hp : Growth d.product) (z : Point) (v : Negative.Vector) : Growth (realise d z v) :=
  ((hξ.smul v.1).add ((hx.sub (hξ.smul z.2)).smul v.2.1)).add
    ((hp.sub (hξ.smul (d.Q z.1 z.2))).smul v.2.2)

/-- A continuous function with at most linear spatial growth defines
a tempered distribution on the cover. -/
theorem continuous_growth {u : Field} (hu : Continuous u.uncurry) (hB : 0 ≤ B)
    (hb : ∀ R : ℝ, 1 ≤ R → ∀ t x, |x| ≤ R → |u t x| ≤ B * R) :
    Growth (inducedDistribution u) := by
  refine ⟨4*B,by positivity,fun R hR φ hs => ?_⟩
  let I := Icc (-R) R
  let S := I ×ˢ I
  have hc : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have h₀ : 0 ≤ R := zero_le_one.trans hR
  have hφ := φ.size_nonneg
  have hz : ∀ p : Point, p ∉ S → φ p • u.uncurry p = 0 := by
    intro p hp
    have hh : p ∉ tsupport φ := by
      intro hx
      obtain ⟨ht,hx⟩ := norm_prod_le_iff.mp (hs p hx)
      exact hp ⟨abs_le.mp ht,abs_le.mp hx⟩
    rw [image_eq_zero_of_notMem_tsupport hh,zero_smul]
  have hi : ∀ p ∈ S, ‖φ p • u.uncurry p‖ ≤ φ.size * (B*R) := by
    intro p hp
    rw [norm_smul]
    exact mul_le_mul (φ.le_size p) (hb R hR p.1 p.2 (abs_le.mpr hp.2))
      (norm_nonneg _) hφ
  have hS : volume.real S = (2 * R)^2 := by
    rw [Measure.real,Measure.volume_eq_prod,Measure.prod_prod,ENNReal.toReal_mul,← Measure.real_def,
      Real.volume_real_Icc_of_le (by linarith : -R ≤ R)]
    ring
  rw [inducedDistribution,Distribution.ofFun_apply (hu.locallyIntegrable.locallyIntegrableOn _),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  refine (norm_setIntegral_le_of_norm_le_const hc.measure_lt_top hi).trans ?_
  rw [hS]
  calc
    _ = 4*B*R^3*φ.size := by ring
    _ ≤ _ := by gcongr; decide

theorem solution_growth {d : Data} (hd : Continuous d.Q.uncurry)
    (hB : 0 ≤ B) (hb : ∀ t x, |d.Q t x| ≤ B) (z : Point) (v : Negative.Vector) :
    Growth (positive d z v) := by
  let A := |v.1| + (1+|z.2|)*|v.2.1| + (2*B)*|v.2.2|
  refine continuous_growth (u := Function.curry (evaluate d z v))
    (evaluate_continuous hd z v) (show 0 ≤ A by unfold A; positivity) ?_
  intro R hR t x hx
  have hx' : |x-z.2| ≤ (1+|z.2|)*R := by
    refine (abs_sub ..).trans ?_
    rw [add_mul,one_mul]
    exact add_le_add hx (le_mul_of_one_le_right (abs_nonneg _) hR)
  have hy : |d.Q t x - d.Q z.1 z.2| ≤ 2*B*R :=
    (abs_sub ..).trans ((add_le_add (hb _ _) (hb _ _)).trans (by
      rw [← two_mul]; exact le_mul_of_one_le_right (by positivity) hR))
  change |v.1 + (x-z.2)*v.2.1 + (d.Q t x - d.Q z.1 z.2)*v.2.2| ≤ _
  calc
    _ ≤ |v.1| * R + ((1+|z.2|)*R)*|v.2.1| + (2*B*R)*|v.2.2| := by
      refine (abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans (add_le_add
        (le_mul_of_one_le_right (abs_nonneg _) hR) ?_)) ?_)
      · rw [abs_mul]
        exact mul_le_mul_of_nonneg_right hx' (abs_nonneg _)
      · rw [abs_mul]
        exact mul_le_mul_of_nonneg_right hy (abs_nonneg _)
    _ = _ := by unfold A; ring

end GPAM.Schwartz
