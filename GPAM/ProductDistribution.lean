module

public import GPAM.Distribution
public import GPAM.HeatBounds
public import GPAM.HolderLimits

/-!
# The renormalized product as a distribution

Multiplying each compactly supported test by the smooth remainder costs a
constant controlled by the support radius and the first two spatial derivatives.
This lets us pass to the limit in the product of the remainder and the driver.
Adding the already constructed limit of the centered product gives the
renormalized product involving the heat potential. The second level is then a
family of distributions obtained by subtracting the base-point value times the
driver.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Real
open scoped Distributions Topology

namespace GPAM

section Multiplier

variable {Y g : ℝ → ℝ → ℝ} {a B C δ : ℝ}

private def scaledMultiplier (Y : ℝ → ℝ → ℝ) (B δ t x : ℝ) : ℝ :=
  Y (δ ^ 2 * t) (δ * x) / (4 * δ ^ 2 * B)

private theorem unit_mul_scaledMultiplier (hY : DerivativeBound Y B)
    (hb : ∀ t x, |Y t x| ≤ B) (hB : 0 < B) (hδ : 1 ≤ δ)
    {ψ : ℝ → ℝ → ℝ} (hψ : UnitTest ψ) :
    UnitTest (fun t x ↦ scaledMultiplier Y B δ t x * ψ t x) := by
  have hc : Continuous (fun z : ℝ × ℝ ↦ (δ ^ 2 * z.1, δ * z.2)) := by fun_prop
  refine ⟨((hY.continuous.comp hc).div_const _).mul hψ.continuous, ?_, ?_⟩
  · intro t
    have hm : ContDiff ℝ 2 (scaledMultiplier Y B δ t) :=
      ((hY.space _).comp (contDiff_const.mul contDiff_id)).div_const _
    have hd := zero_lt_one.trans_le hδ
    have hpos : 0 < 4 * δ ^ 2 * B := by positivity
    have h₁ : δ ≤ δ ^ 2 := le_self_pow₀ hδ (by decide)
    have he : deriv (scaledMultiplier Y B δ t) =
        fun x ↦ δ * deriv (Y (δ ^ 2 * t)) (δ * x) / (4 * δ ^ 2 * B) := by
      funext x
      unfold scaledMultiplier
      rw [deriv_div_const, deriv_comp_mul_left, smul_eq_mul]
    refine (hψ.slice t).mul_quarter hm ?_ ?_ ?_
    · intro x _
      rw [scaledMultiplier, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
      exact ((hb _ _).trans (le_mul_of_one_le_left hB.le (hδ.trans h₁))).trans_eq (by ring)
    · intro x _
      rw [he, abs_div, abs_of_pos hpos, div_le_iff₀ hpos, abs_mul, abs_of_pos hd]
      exact (mul_le_mul h₁ (hY.dx _ _) (abs_nonneg _) (sq_nonneg _)).trans_eq (by ring)
    · intro x _
      rw [he, deriv_div_const, deriv_const_mul_field, deriv_comp_mul_left, smul_eq_mul,
        abs_div, abs_of_pos hpos, div_le_iff₀ hpos, abs_mul, abs_mul, abs_of_pos hd,
        ← mul_assoc, ← sq]
      exact (mul_le_mul_of_nonneg_left (hY.dxx _ _) (sq_nonneg _)).trans_eq (by ring)
  · intro t ht
    simp [hψ.time_support _ ht, Pi.zero_def]

/-- On any fixed compact support, a bounded multiplier with two bounded spatial
derivatives preserves the uniform seminorm bound. -/
theorem PlaneTest.induced_mul_bound (hg : Continuous g.uncurry) (ht : TestBound g a C)
    (hY : DerivativeBound Y B) (hb : ∀ t x, |Y t x| ≤ B) (hB : 0 < B)
    (hδ : 1 ≤ δ) (φ : PlaneTest) (hs : ∀ p ∈ tsupport φ, ‖p‖ ≤ δ) :
    ‖inducedDistribution (Y * g) φ‖ ≤ (δ ^ 5 * (4 * δ ^ 2 * B) * (C * δ ^ a)) * φ.size := by
  by_cases hφ : φ = 0
  · simp [hφ]
  have hd := zero_lt_one.trans_le hδ
  let ψ := normalized φ δ
  let χ (t x : ℝ) := scaledMultiplier Y B δ t x * ψ t x
  have hχ : UnitTest χ :=
    unit_mul_scaledMultiplier hY hb hB hδ (unit_normalized hφ hδ hs)
  have he (t x : ℝ) : (Y * g) t x * scaledTest ψ δ 0 0 t x =
      4 * δ ^ 2 * B * (g t x * scaledTest χ δ 0 0 t x) := by
    unfold scaledTest testSlice χ scaledMultiplier
    rw [sub_zero, sub_zero, mul_div_cancel₀ _ (sq_pos_of_pos hd).ne',
      mul_div_cancel₀ _ hd.ne', Pi.mul_apply, Pi.mul_apply]
    field_simp
  have hp : testPair (Y * g) ψ δ 0 0 = 4 * δ ^ 2 * B * testPair g χ δ 0 0 := by
    unfold testPair
    simp_rw [he, integral_const_mul]
  have hc : Continuous (Y * g).uncurry := hY.continuous.mul hg
  rw [induced_normalized hc hφ hδ, hp, Real.norm_eq_abs, abs_mul, abs_mul (4 * δ ^ 2 * B),
    abs_of_pos (show 0 < 4 * δ ^ 2 * B by positivity),
    abs_of_pos (show 0 < δ ^ 5 * φ.size from mul_pos (by positivity) (size_pos hφ))]
  have hf := size_pos hφ
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (ht χ hχ δ hd 0 0) (by positivity)) (by positivity)).trans_eq (by ring)

end Multiplier

section ProductLimit

variable {Y g : ℕ → ℝ → ℝ → ℝ} {a B C : ℝ}

/-- Sequential stability of multiplying the driver by a bounded differentiable
remainder, under the convergence bounds used in the construction. -/
theorem tendsto_inducedDistribution_mul
    (hg : ∀ n, Continuous (g n).uncurry) (hC : 0 < C) (ht : ∀ n, TestBound (g n) a C)
    (hgc : ∀ ε : ℝ, 0 < ε → ∃ J : ℕ, ∀ m ≥ J, ∀ n ≥ J, TestBound (g n - g m) a ε)
    (hB : 0 < B) (hY : ∀ n, DerivativeBound (Y n) B ∧ ∀ t x, |Y n t x| ≤ B)
    (hYc : ∀ ε : ℝ, 0 < ε → ∃ J : ℕ, ∀ m ≥ J, ∀ n ≥ J,
      DerivativeBound (Y n - Y m) ε ∧ ∀ t x, |Y n t x - Y m t x| ≤ ε) :
    Tendsto (fun n ↦ inducedDistribution (Y n * g n)) atTop
      (𝓝 (limUnder atTop (fun n ↦ inducedDistribution (Y n * g n)))) := by
  have hu (n : ℕ) : Continuous (Y n * g n).uncurry := (hY n).1.continuous.mul (hg n)
  apply tendsto_nhds_limUnder
  apply distributional_limit
  · intro φ
    by_cases hφ : φ = 0
    · exact ⟨0, by simp [hφ]⟩
    obtain ⟨δ, hδ, hs⟩ := φ.exists_radius
    have hd := zero_lt_one.trans_le hδ
    have hf := PlaneTest.size_pos hφ
    apply cauchySeq_tendsto_of_complete
    refine Metric.cauchySeq_iff.mpr ?_
    intro ε hε
    let M := δ ^ 5 * (4 * δ ^ 2) * ((B + C) * δ ^ a) * φ.size
    have hM : 0 < M := by unfold M; positivity
    let η := (ε / 2) / M
    have hη : 0 < η := by unfold η; positivity
    obtain ⟨I, hi⟩ := hgc η hη
    obtain ⟨J, hj⟩ := hYc η hη
    refine ⟨max I J, fun n hn m hm ↦ ?_⟩
    obtain ⟨hmI, hmJ⟩ := max_le_iff.mp hm
    obtain ⟨hnI, hnJ⟩ := max_le_iff.mp hn
    obtain ⟨hdiff, hval⟩ := hj m hmJ n hnJ
    have he : Y n * g n - Y m * g m = Y n * (g n - g m) + (Y n - Y m) * g m := by ring
    have hc : Continuous (g n - g m).uncurry := (hg n).sub (hg m)
    have hc₁ : Continuous (Y n * (g n - g m)).uncurry := (hY n).1.continuous.mul hc
    have hc₂ : Continuous ((Y n - Y m) * g m).uncurry := hdiff.continuous.mul (hg m)
    have ha := PlaneTest.induced_mul_bound hc (hi m hmI n hnI)
      (hY n).1 (hY n).2 hB hδ φ hs
    have hb := PlaneTest.induced_mul_bound (hg m) (ht m) hdiff hval hη hδ φ hs
    rw [dist_eq_norm, ← sub_apply, ← inducedDistribution_sub (hu n) (hu m),
      he, inducedDistribution_add hc₁ hc₂, add_apply]
    refine ((norm_add_le ..).trans (add_le_add ha hb)).trans_lt ?_
    calc
      _ = η * M := by unfold M; ring
      _ = ε / 2 := div_mul_cancel₀ _ hM.ne'
      _ < ε := half_lt_self hε
  · intro δ hδ
    exact ⟨_, fun φ hs n ↦ PlaneTest.induced_mul_bound (hg n) (ht n)
      (hY n).1 (hY n).2 hB hδ φ hs⟩

end ProductLimit

/-- The finite renormalized product for the heat potential. -/
def truncProduct (F f c : ℝ → ℝ) (N : ℕ) (T : ℝ) : ℝ → ℝ → ℝ :=
  heatPotential F N T * truncNoise f N T - truncCounterterm c N T

/-- The distributional limit of the renormalized product. -/
def productDistribution (F f c : ℝ → ℝ) (T : ℝ) : PlaneDistribution :=
  limUnder atTop (fun n ↦ inducedDistribution (truncProduct F f c n T))

/-- Subtracting the value of the limiting potential at the base point
gives the second level as a distribution on the whole plane. -/
def secondDistribution (F f c : ℝ → ℝ) (T s y : ℝ) : PlaneDistribution :=
  productDistribution F f c T -
    holderLimit (fun n ↦ heatPotential F n T) s y • noiseDistribution f T

namespace RealBump

variable {F f c : ℝ → ℝ} (h : RealBump F f c)
include h

theorem truncProduct_eq (n : ℕ) (T : ℝ) :
    truncProduct F f c n T = truncZ F f c n T + Heat.remainder F n T * truncNoise f n T := by
  funext t x
  simp only [truncProduct, heatPotential, Pi.sub_apply, Pi.add_apply, Pi.mul_apply, h.truncZ_eq]
  ring

theorem continuous_truncProduct (n : ℕ) (T : ℝ) :
    Continuous (truncProduct F f c n T).uncurry := by
  obtain ⟨_, _, hb⟩ := Heat.remainder_bounds h
  rw [h.truncProduct_eq]
  exact (h.smooth_truncZ n T).continuous.add
    ((hb T n).1.continuous.mul (h.smooth_truncNoise n T).continuous)

theorem tendsto_remainder_product (T : ℝ) :
    Tendsto (fun n ↦ inducedDistribution (Heat.remainder F n T * truncNoise f n T)) atTop
      (𝓝 (limUnder atTop (fun n ↦ inducedDistribution
        (Heat.remainder F n T * truncNoise f n T)))) := by
  obtain ⟨C, hC, hc⟩ := h.truncation_bounds (p := 5 / 4) (by norm_num) (by norm_num)
  obtain ⟨B, hB, hb⟩ := Heat.remainder_bounds h
  refine tendsto_inducedDistribution_mul (Y := fun n ↦ Heat.remainder F n T)
    (g := fun n ↦ truncNoise f n T) (fun n ↦ (h.smooth_truncNoise n T).continuous) hC
    (fun n ↦ (hc T n).1) ?_ hB (hb T) ?_
  · intro ε hε
    obtain ⟨J, hj⟩ := h.truncation_cauchy (p := 5 / 4) (by norm_num) (by norm_num) hε
    exact ⟨J, fun m hm n hn ↦ (hj T m hm n hn).1⟩
  · intro ε hε
    obtain ⟨J, hj⟩ := Heat.remainder_cauchy h hε
    exact ⟨J, hj T⟩

theorem tendsto_productDistribution (T : ℝ) :
    Tendsto (fun n ↦ inducedDistribution (truncProduct F f c n T)) atTop
      (𝓝 (productDistribution F f c T)) := by
  apply tendsto_nhds_limUnder
  refine ⟨_, ((h.tendsto_distributions T).2.add (h.tendsto_remainder_product T)).congr
    (fun n ↦ ?_)⟩
  obtain ⟨_, _, hb⟩ := Heat.remainder_bounds h
  have hr : Continuous (Heat.remainder F n T * truncNoise f n T).uncurry :=
    (hb T n).1.continuous.mul (h.smooth_truncNoise n T).continuous
  rw [h.truncProduct_eq, inducedDistribution_add (h.smooth_truncZ n T).continuous hr]

theorem tendsto_heatPotential_pointwise (T t x : ℝ) :
    Tendsto (fun n ↦ heatPotential F n T t x) atTop
      (𝓝 (holderLimit (fun n ↦ heatPotential F n T) t x)) := by
  apply tendsto_holderLimit (a := 2 - 5 / 4)
  intro ε hε
  refine h.holder_Q_cauchy (p := 5 / 4) (T := T) (by norm_num) (by norm_num) ?_ hε
  intro η hη
  obtain ⟨J, hj⟩ := h.heatPotential_cauchy hη
  exact ⟨J, hj T⟩

theorem tendsto_secondDistribution (T s y : ℝ) :
    Tendsto (fun n ↦ inducedDistribution (secondLevel f c n T (heatPotential F n T) s y))
      atTop (𝓝 (secondDistribution F f c T s y)) := by
  refine ((h.tendsto_productDistribution T).sub
    ((h.tendsto_heatPotential_pointwise T s y).smul (h.tendsto_distributions T).1)).congr
      (fun n ↦ ?_)
  have he : secondLevel f c n T (heatPotential F n T) s y =
      truncProduct F f c n T - heatPotential F n T s y • truncNoise f n T := by
    funext t x
    simp only [truncProduct, secondLevel, Pi.sub_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hc : Continuous (heatPotential F n T s y • truncNoise f n T).uncurry :=
    (h.smooth_truncNoise n T).continuous.const_smul (heatPotential F n T s y)
  rw [he, inducedDistribution_sub (h.continuous_truncProduct n T) hc, inducedDistribution_smul]

end RealBump

end GPAM
