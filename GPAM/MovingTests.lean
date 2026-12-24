module

public import GPAM.SpatialSchauderIdentity
public import GPAM.WaveHeat
public import GPAM.SpatialLevel

/-! Spatial testing of a family of carriers whose time support may grow. -/
@[expose] public section
noncomputable section

open Set Real Filter MeasureTheory
open scoped ContDiff
namespace GPAM.Six.Osc
open Negative

variable {A : ℕ → Field} {u : Field} {p a C : ℝ}

/-- The bound may depend on the derivative, but not on the index. -/
def UniformPartials (A : ℕ → Field) : Prop :=
  ∀ q : List Axis, ∃ M : ℝ, 0 < M ∧ ∀ n : ℕ, 1 ≤ (n:ℝ) →
    ∀ t x, |mixed q (A n) t x| ≤ M

theorem UniformPartials.dx (hu : UniformPartials A) :
    UniformPartials (fun n => kernelDx (A n)) := by
  intro q
  obtain ⟨B,hB,hb⟩ := hu (q ++ [.space])
  simp only [mixed_append q [.space],mixed] at hb
  exact ⟨B,hB,hb⟩

theorem UniformPartials.heat (hu : UniformPartials A)
    (hA : ∀ n : ℕ, 1 ≤ (n:ℝ) → BandKernel (A n)) :
    UniformPartials (fun n => scalarHeat (A n)) := by
  intro q
  obtain ⟨B,hB,hb⟩ := hu (q ++ [.time])
  obtain ⟨D,hD,hd⟩ := hu.dx.dx q
  refine ⟨B+D,by positivity,fun n hn t x => ?_⟩
  have ht := hb n hn t x
  rw [mixed_append] at ht
  change |mixed q (mixed [.time] (A n) - kernelDx (kernelDx (A n))) t x| ≤ _
  rw [mixed_sub_smooth (band_mixed (hA n hn) [.time]).smooth (hA n hn).dx.dx.smooth]
  exact (abs_sub _ _).trans (add_le_add ht (hd n hn t x))

theorem uniform_derivatives (hA : ∀ n : ℕ, 1 ≤ (n:ℝ) → ContDiff ℝ ∞ (A n).uncurry)
    {r : ℕ → ℝ} (hr : ∀ n : ℕ, 1 ≤ (n:ℝ) → 0 < r n)
    (hu : ∀ q : List Axis, ∃ M : ℝ, 0 < M ∧ ∀ n : ℕ, 1 ≤ (n:ℝ) →
      ∀ t x, |mixed q (A n) t x| ≤ M / r n) :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, 1 ≤ (n:ℝ) →
      DerivativeBound (A n) (B / r n) ∧ ∀ t x, |A n t x| ≤ B / r n := by
  obtain ⟨B,hB,hb⟩ := hu []
  obtain ⟨D,hD,hd⟩ := hu [.time]
  obtain ⟨E,hE,he⟩ := hu [.space]
  obtain ⟨F,hF,hf⟩ := hu [.space,.space]
  refine ⟨B+D+E+F,by positivity,fun n hn => ?_⟩
  have hr' := (hr n hn).le
  have h := hA n hn
  have ht (x : ℝ) : ContDiff ℝ ∞ (fun t => A n t x) :=
    h.comp (contDiff_id.prodMk contDiff_const)
  have hx (t : ℝ) : ContDiff ℝ ∞ (A n t) :=
    h.comp (contDiff_const.prodMk contDiff_id)
  exact ⟨⟨h.continuous,fun x => (ht x).differentiable (by simp),fun t => (hx t).of_le (by simp),
    fun t x => (hd n hn t x).trans (div_le_div_of_nonneg_right (by linarith) hr'),
    fun t x => (he n hn t x).trans (div_le_div_of_nonneg_right (by linarith) hr'),
    fun t x => (hf n hn t x).trans (div_le_div_of_nonneg_right (by linarith) hr')⟩,
    fun t x => (hb n hn t x).trans (div_le_div_of_nonneg_right (by linarith) hr')⟩

theorem UniformPartials.bounds (hu : UniformPartials A)
    (hA : ∀ n : ℕ, 1 ≤ (n:ℝ) → BandKernel (A n)) :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, 1 ≤ (n:ℝ) →
      DerivativeBound (A n) B ∧ ∀ t x, |A n t x| ≤ B := by
  simpa only [div_one] using uniform_derivatives (A := A) (fun n hn => (hA n hn).smooth)
    (r := fun _ => 1) (fun _ _ => zero_lt_one) (by simpa only [div_one] using! hu)

theorem spatial_const_mul (hu : SpatialBound u p C) (ha : 0 ≤ a) :
    SpatialBound (fun t x => a * u t x) p (a*C) := by
  intro t φ hφ δ hd h₁ y
  simpa only [spatialPair,mul_assoc,integral_const_mul,abs_mul,abs_of_nonneg ha] using
    mul_le_mul_of_nonneg_left (hu t φ hφ δ hd h₁ y) ha

theorem spatial_small (hu : SpatialBound u p C) : Small u p (2*C) := by
  intro φ hφ δ hδ h₁ s y
  let I := Icc (s-δ^2) (s+δ^2)
  let G (t : ℝ) := ∫ x, u t x * scaledTest φ δ s y t x
  have hz : ∀ t, t ∉ I → G t = 0 := by
    intro t ht
    simp [G,hφ.scaledTest_time_zero hδ ht]
  have hb : ∀ t ∈ I, ‖G t‖ ≤ C * δ ^ p / δ^2 := by
    intro t _
    rw [norm_eq_abs,le_div_iff₀' (by positivity)]
    have hi := hu t _ (hφ.slice ((t-s)/δ^2)) δ hδ h₁ y
    rw [spatialPair_eq hδ,abs_mul,abs_of_pos (sq_pos_of_pos hδ)] at hi
    exact hi
  change |∫ t, G t| ≤ _
  rw [← norm_eq_abs,← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  refine (norm_setIntegral_le_of_norm_le_const isCompact_Icc.measure_lt_top hb).trans_eq ?_
  rw [volume_real_Icc_of_le (by linarith [sq_nonneg δ] : s - δ^2 ≤ s + δ^2)]
  field_simp
  ring

theorem profile_spatial {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (hb : ∀ x, |F x| ≤ 1)
    (he : ∀ x, F x = -deriv (deriv F) x) (hp : -2 ≤ p) (hp' : p ≤ 0)
    {n : ℝ} (hn : 0 < n) :
    SpatialBound (fun _ x => F (n*x)) p (2 * n^p) := by
  intro t ψ hψ δ hδ _ y
  have hs := hψ.compact_testSlice hδ y
  have hc := hψ.smooth_testSlice δ y
  have hc' : ContDiff ℝ 1 (deriv (testSlice δ y ψ)) := hc.deriv'
  have ha := abs_integral_dilate_le_min 2 zero_le_one hb hb hn hδ zero_le_two
    (hc.continuous.integrable_of_hasCompactSupport hs)
    (hc'.continuous_deriv_one.integrable_of_hasCompactSupport hs.deriv.deriv)
    (hψ.integral_testSlice hδ y) (hψ.integral_deriv_deriv_testSlice hδ y)
    (integral_neg_deriv_deriv_dilate hF he hc hs n)
  have hl : min 1 ((δ*n)^2)⁻¹ ≤ (δ*n)^p := by
    rcases le_total (δ*n) 1 with h|h
    · exact (min_le_left ..).trans (one_le_rpow_of_pos_of_le_one_of_nonpos (by positivity) h hp')
    exact (min_le_right ..).trans (by simpa only [rpow_neg (mul_pos hδ hn).le,rpow_two]
      using rpow_le_rpow_of_exponent_le h hp)
  rw [spatialPair_eq hδ,abs_mul,abs_of_pos (sq_pos_of_pos hδ)]
  refine (mul_le_mul_of_nonneg_left (ha.trans (mul_le_mul_of_nonneg_left hl
    (by positivity))) (sq_nonneg δ)).trans_eq ?_
  rw [mul_rpow hδ.le hn.le]
  field_simp

end GPAM.Six.Osc
