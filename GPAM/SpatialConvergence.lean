module

public import GPAM.SpatialTests
public import GPAM.Bounds
public import GPAM.KernelLimit

/-! Uniform spatial estimates of Proposition 3.2.
The spatial limits are actual slices, even at the explosion time. -/
@[expose] public section
noncomputable section

open Real Filter Topology MeasureTheory Set
namespace GPAM

namespace SpatialBound

variable {g : ℝ → ℝ → ℝ} {a C B : ℝ}

theorem mono (h : SpatialBound g a C) (hC : C ≤ B) : SpatialBound g a B :=
  fun t φ hφ δ hd h₁ y => (h t φ hφ δ hd h₁ y).trans
    (mul_le_mul_of_nonneg_right hC (by positivity))

theorem neg (h : SpatialBound g a C) : SpatialBound (-g) a C := by
  intro t φ hφ δ hd h₁ y
  simpa only [spatialPair, Pi.neg_apply, neg_mul, integral_neg, abs_neg] using h t φ hφ δ hd h₁ y

theorem sum {u : ℕ → ℝ → ℝ → ℝ} {S : Finset ℕ} {M : ℕ → ℝ}
    (hu : ∀ j ∈ S, Continuous (u j).uncurry)
    (hb : ∀ j ∈ S, SpatialBound (u j) a (M j)) :
    SpatialBound (fun t x => ∑ j ∈ S, u j t x) a (∑ j ∈ S, M j) := by
  intro t φ hφ δ hd h₁ y
  have hi (j) (hj : j ∈ S) : Integrable fun x => u j t x * spatialTest δ y φ x := by
    have hc : Continuous (u j t) := (hu j hj).comp (continuous_const.prodMk continuous_id)
    rw [spatialTest_eq hd]
    exact (hc.mul (continuous_const.mul (hφ.smooth_testSlice δ y).continuous)).integrable_of_hasCompactSupport
      (hφ.compact_testSlice hd y).mul_left.mul_left
  simp only [spatialPair, Finset.sum_mul]
  rw [integral_finsetSum S hi]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun j hj => hb j hj t φ hφ δ hd h₁ y)

end SpatialBound

variable {u : ℕ → ℝ → ℝ → ℝ} {M : ℕ → ℝ} {a ε : ℝ}

private theorem spatial_bound (hM : Summable M) (hm : ∀ j, 0 ≤ M j)
    (hu : ∀ j, 2 ≤ j → Continuous (u j).uncurry)
    (hb : ∀ j, 2 ≤ j → SpatialBound (u j) a (M j)) (N : ℕ) :
    SpatialBound (fun t x => ∑ j ∈ Finset.Icc 2 N, u j t x) a (1 + ∑' j, M j) := by
  refine (SpatialBound.sum (M := M) (fun j hj => hu j (Finset.mem_Icc.mp hj).1)
    (fun j hj => hb j (Finset.mem_Icc.mp hj).1)).mono ?_
  exact (hM.sum_le_tsum _ (fun j _ => hm j)).trans (le_add_of_nonneg_left zero_le_one)

private theorem spatial_tail {S : Finset ℕ}
    (htail : ∀ R : Finset ℕ, Disjoint R S → ‖∑ j ∈ R, M j‖ < ε)
    (hu : ∀ j, 2 ≤ j → Continuous (u j).uncurry)
    (hb : ∀ j, 2 ≤ j → SpatialBound (u j) a (M j))
    {m n : ℕ} (hm : S.sup id ≤ m) (hmn : m ≤ n) :
    SpatialBound ((fun t x => ∑ j ∈ Finset.Icc 2 n, u j t x) -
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
  refine (SpatialBound.sum (M := M) (fun j h => hu j (hj j h))
    (fun j h => hb j (hj j h))).mono ?_
  exact (le_abs_self _).trans (htail R hd).le

namespace RealBump

variable {F f c : ℝ → ℝ} (h : RealBump F f c) {p : ℝ}
include h

/-- Cancel the time normalization before summing the spatial estimates. -/
theorem summable_spatial_bounds (hp : 1 < p) (hp' : p < 4 / 3) :
    ∃ M : ℕ → ℝ, Summable M ∧ (∀ j, 0 ≤ M j) ∧ ∀ j : ℕ, 2 ≤ j → ∀ T : ℝ,
      SpatialBound (noiseTerm f T j) (-p) (M j) ∧
      SpatialBound (zTerm F f c T j) (2 - 2 * p) (M j) := by
  obtain ⟨D, hD, hd⟩ := mode_amplitude_bounds
  obtain ⟨M, hM, hm, hb⟩ := h.summable_pairing_bounds hp hp'
  refine ⟨fun j => D * M j, hM.mul_left D, fun j => mul_nonneg hD.le (hm j), ?_⟩
  intro j hj T
  constructor
  · intro t ψ hψ δ hδ _ y
    rw [spatialPair_eq hδ, abs_mul, abs_of_pos (sq_pos_of_pos hδ)]
    have hi := (hb j δ hδ y ψ hψ).1
    rw [mul_assoc (M j)] at hi
    exact (mul_le_mul_of_nonneg_left (apply_amplitude_bound hD (hd j hj T t).1 hi)
      (sq_nonneg δ)).trans_eq (by field_simp)
  · intro t ψ hψ δ hδ _ y
    rw [spatialPair_eq hδ, abs_mul, abs_of_pos (sq_pos_of_pos hδ)]
    have hi := (hb j δ hδ y ψ hψ).2
    rw [mul_assoc (M j)] at hi
    exact (mul_le_mul_of_nonneg_left (apply_amplitude_bound hD (hd j hj T t).2 hi)
      (sq_nonneg δ)).trans_eq (by field_simp)

/-- Uniform in the terminal time, dyadic cutoff, base point, test and scale. -/
theorem spatial_bounds (hp : 1 < p) (hp' : p < 4 / 3) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T : ℝ) (N : ℕ),
      SpatialBound (truncNoise f N T) (-p) C ∧
      SpatialBound (truncZ F f c N T) (2 - 2 * p) C := by
  obtain ⟨M, hM, hm, hb⟩ := h.summable_spatial_bounds hp hp'
  refine ⟨1 + ∑' j, M j, add_pos_of_pos_of_nonneg zero_lt_one (tsum_nonneg hm), ?_⟩
  intro T N
  exact ⟨spatial_bound (u := noiseTerm f T) hM hm (fun _ hj =>
      (h.smooth_noiseTerm hj T).continuous) (fun j hj => (hb j hj T).1) N,
    spatial_bound (u := zTerm F f c T) hM hm (fun _ hj =>
      (h.smooth_zTerm hj T).continuous) (fun j hj => (hb j hj T).2) N⟩

/-- The two families are Cauchy in the same spatial testing bounds. -/
theorem spatial_cauchy (hp : 1 < p) (hp' : p < 4 / 3) (hε : 0 < ε) :
    ∃ J : ℕ, ∀ T : ℝ, ∀ m ≥ J, ∀ n ≥ J,
      SpatialBound (truncNoise f n T - truncNoise f m T) (-p) ε ∧
      SpatialBound (truncZ F f c n T - truncZ F f c m T) (2 - 2 * p) ε := by
  obtain ⟨M, hM, _, hb⟩ := h.summable_spatial_bounds hp hp'
  obtain ⟨S, hS⟩ := summable_iff_vanishing_norm.mp hM ε hε
  refine ⟨S.sup id, ?_⟩
  intro T
  have htail {m n : ℕ} (hm : S.sup id ≤ m) (hmn : m ≤ n) :
      SpatialBound (truncNoise f n T - truncNoise f m T) (-p) ε ∧
      SpatialBound (truncZ F f c n T - truncZ F f c m T) (2 - 2 * p) ε :=
    ⟨spatial_tail (u := noiseTerm f T) hS (fun _ hj =>
        (h.smooth_noiseTerm hj T).continuous) (fun j hj => (hb j hj T).1) hm hmn,
      spatial_tail (u := zTerm F f c T) hS (fun _ hj =>
        (h.smooth_zTerm hj T).continuous) (fun j hj => (hb j hj T).2) hm hmn⟩
  intro m hm n hn
  rcases le_total m n with hmn | hnm
  · exact htail hm hmn
  · obtain ⟨h₁, h₂⟩ := htail hn hnm
    simpa only [neg_sub] using And.intro h₁.neg h₂.neg

omit h in
theorem zero_after {T t : ℝ} (ht : T ≤ t) (f c : ℝ → ℝ) :
    noise f T t = 0 ∧ counterterm c T t = 0 := by
  have hn : logRadius T t ≤ 0 := by
    rw [logRadius_eq]
    exact div_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr (sub_nonpos.mpr ht))
      (Real.log_nonneg one_le_two)
  constructor <;> funext x <;> simp [noise, oscillation, counterterm, wave, subtraction,
    Nat.ceil_eq_zero.mpr hn, waves, Finset.Icc_eq_empty_of_lt]

/-- Every fixed time slice is eventually constant, including t = T. -/
theorem stable_slice (T t : ℝ) :
    ∀ᶠ n : ℕ in atTop, truncNoise f n T t = noise f T t ∧
      truncPotential F n T t = spatialPotential F T t ∧
      truncZ F f c n T t = (spatialPotential F T * noise f T - counterterm c T) t := by
  rcases lt_or_ge t T with ht|ht
  · filter_upwards [h.eventually_truncations_eq_past ht] with n hn
    exact ⟨(hn t le_rfl).1, (hn t le_rfl).2.1, (hn t le_rfl).2.2.2⟩
  apply Eventually.of_forall
  intro n
  obtain ⟨hx,hc⟩ := zero_after ht f c
  refine ⟨?_,?_,?_⟩ <;> funext x <;>
    simp [hx,hc,truncZ_of_le _ _ _ _ ht,truncNoise_of_le _ _ ht,
      truncPotential_of_le _ _ ht,spatialPotential_of_le _ ht]

/-- The spatial limits of ξᴺ and Eᴺ are uniform over all times. -/
theorem spatial_convergence (hp : 1 < p) (hp' : p < 4/3) (hε : 0 < ε) :
    ∃ J : ℕ, ∀ T : ℝ, ∀ n ≥ J,
      SpatialBound (truncNoise f n T - noise f T) (-p) ε ∧
      SpatialBound (truncZ F f c n T - (spatialPotential F T * noise f T - counterterm c T))
        (2-2*p) ε := by
  obtain ⟨J,hJ⟩ := h.spatial_cauchy hp hp' hε
  refine ⟨J, fun T n hn => ?_⟩
  constructor <;> intro t φ hφ δ hd h₁ y
  · obtain ⟨m,hm,hx,_,_⟩ := ((eventually_ge_atTop J).and (h.stable_slice T t)).exists
    simpa only [Pi.sub_apply,hx] using (hJ T m hm n hn).1 t φ hφ δ hd h₁ y
  · obtain ⟨m,hm,_,_,hz⟩ := ((eventually_ge_atTop J).and (h.stable_slice T t)).exists
    simpa only [Pi.sub_apply,hz] using (hJ T m hm n hn).2 t φ hφ δ hd h₁ y

theorem spatial_noise (T : ℝ) (hε : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ SpatialBound (noise f T) (-1-ε) B := by
  let p := min (5/4 : ℝ) (1+ε)
  have hp : 1 < p := lt_min (by norm_num) (by linarith)
  have hp' : p < 4/3 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  obtain ⟨B,hB,hb⟩ := h.spatial_bounds hp hp'
  refine ⟨B,hB, fun t φ hφ δ hd h₁ y => ?_⟩
  obtain ⟨n,hx,_,_⟩ := (h.stable_slice T t).exists
  rw [← hx]
  exact ((hb T n).1 t φ hφ δ hd h₁ y).trans
    (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_ge hd h₁
      (by linarith [show p ≤ 1 + ε from min_le_right _ _])) hB.le)

end RealBump
end GPAM
