module

public import GPAM.MovingTests
public import GPAM.SpatialProduct

/-! Scale bounds for the oscillatory source in Lemma 4.2.
Only the mixed derivative bounds of the amplitudes are needed here. -/

public section
noncomputable section

open Real Filter MeasureTheory
namespace GPAM.Six.Osc
open Negative

variable {A : ℕ → Field} {p : ℝ} (hA : ∀ n : ℕ, 1 ≤ (n:ℝ) → BandKernel (A n))
  (hu : UniformPartials A)

private theorem cosine {r : ℝ} (hr : 0 < r) (hp : -2 ≤ p) (hp' : p ≤ 0) :
    SpatialBound (fun _ x => cos (r*x)) p (2*r^p) :=
  profile_spatial contDiff_cos abs_cos_le_one
    (fun x => by simp only [deriv_cos', deriv.fun_neg, Real.deriv_sin, neg_neg]) hp hp' hr

private theorem sine {r : ℝ} (hr : 0 < r) (hp : -2 ≤ p) (hp' : p ≤ 0) :
    SpatialBound (fun _ x => sin (r*x)) p (2*r^p) :=
  profile_spatial contDiff_sin abs_sin_le_one
    (fun x => by simp only [Real.deriv_sin, Real.deriv_cos, neg_neg]) hp hp' hr

private theorem spatial_bound_nonpos {u : Field} {B : ℝ} (hp : p ≤ 0) (hB : 0 ≤ B)
    (h : ∀ t x, |u t x| ≤ B) : SpatialBound u p (2 * B) := by
  intro t φ hφ δ hδ h₁ y
  refine le_trans ?_ (le_mul_of_one_le_right (by positivity : 0 ≤ 2 * B)
    (one_le_rpow_of_pos_of_le_one_of_nonpos hδ h₁ hp))
  have hi := abs_integral_dilate_le (h t)
    ((hφ.smooth_testSlice δ y).continuous.integrable_of_hasCompactSupport
      (hφ.compact_testSlice hδ y)) 1
  simp only [one_mul] at hi
  rw [spatialPair_eq hδ, abs_mul, abs_of_nonneg (sq_nonneg _)]
  refine (mul_le_mul_of_nonneg_left (hi.trans (mul_le_mul_of_nonneg_left
    (hφ.integral_testSlice hδ y) hB)) (sq_nonneg δ)).trans_eq ?_
  field_simp

/-- A uniformly bounded field satisfies the spatial test estimate at exponent zero. -/
theorem spatial_of_bound {u : Field} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ t x, |u t x| ≤ B) : SpatialBound u 0 (2 * B) :=
  spatial_bound_nonpos le_rfl hB h

include hA hu

theorem moving_heat_spatial (hp : -2 ≤ p) (hp' : p ≤ 0) :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, 1 ≤ (n:ℝ) →
      SpatialBound (scalarHeat (wave (A n) n)) p (B * (n:ℝ)^(1+p)) := by
  obtain ⟨B,hB,hb⟩ := hu.bounds hA
  obtain ⟨D,hD,hd⟩ := hu.dx.bounds (fun n hn => (hA n hn).dx)
  obtain ⟨E,hE,he⟩ := (hu.heat hA).bounds (fun n hn => (hA n hn).heat)
  refine ⟨18*B+36*D+18*E,by positivity,fun n hn => ?_⟩
  have hn' := zero_lt_one.trans_le hn
  let c : Field := fun _ x => cos (n*x)
  let s : Field := fun _ x => sin (n*x)
  have hc : Continuous c.uncurry := continuous_cos.comp (continuous_snd.const_mul _)
  have hs : Continuous s.uncurry := continuous_sin.comp (continuous_snd.const_mul _)
  have h₁ := spatial_const_mul (spatial_multiplier (β := -p)
    (by simpa only [neg_neg] using (cosine hn' hp hp' : SpatialBound c p _))
    hc (hb n hn).1 (hb n hn).2 hB (by positivity)) hn'.le
  have h₂ := spatial_const_mul (spatial_multiplier (β := -p)
    (by simpa only [neg_neg] using (sine hn' hp hp' : SpatialBound s p _))
    hs (hd n hn).1 (hd n hn).2 hD (by positivity)) zero_le_two
  have h₃ := spatial_const_mul (spatial_multiplier (β := -p)
    (by simpa only [neg_neg] using (cosine hn' hp hp' : SpatialBound c p _))
    hc (he n hn).1 (he n hn).2 hE (by positivity)) (inv_nonneg.mpr hn'.le)
  have h := spatial_add_bound (spatial_add_bound h₁ h₂
    (((hb n hn).1.continuous.mul hc).const_mul _) (((hd n hn).1.continuous.mul hs).const_mul _))
    h₃ ((((hb n hn).1.continuous.mul hc).const_mul (n:ℝ)).add
      (((hd n hn).1.continuous.mul hs).const_mul 2)) (((he n hn).1.continuous.mul hc).const_mul _)
  rw [neg_neg] at h
  convert h.mono (B := (18*B+36*D+18*E)*(n:ℝ)^(1+p)) ?_ using 1
  · funext t x
    simp only [wave_heat (hA n hn) hn', Pi.add_apply, Pi.mul_apply, c, s]
    ring
  rw [rpow_add hn',rpow_one]
  have h₄ : (n:ℝ)⁻¹ ≤ (n:ℝ) := (inv_le_one_of_one_le₀ hn).trans hn
  nlinarith [mul_le_mul_of_nonneg_right hn (show 0 ≤ D * (n:ℝ)^p by positivity),
    mul_le_mul_of_nonneg_right h₄ (show 0 ≤ E * (n:ℝ)^p by positivity)]

/-- Equation (osc-test) before interpolation, on every spatial slice. -/
theorem moving_envelope :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, 1 ≤ (n:ℝ) → ∀ t φ, UnitSlice φ →
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ y,
      |spatialPair (scalarHeat (wave (A n) n) t) φ δ y| ≤ B * n / (1 + n*δ)^2 := by
  obtain ⟨B,hB,hb⟩ := moving_heat_spatial hA hu (by norm_num : (-2:ℝ) ≤ 0) le_rfl
  obtain ⟨E,hE,he⟩ := moving_heat_spatial hA hu le_rfl (by norm_num : (-2:ℝ) ≤ 0)
  refine ⟨4*(B+E),by positivity,fun n hn t φ hφ δ hδ h₁ y => ?_⟩
  have hn0 := zero_lt_one.trans_le hn
  rcases le_total ((n:ℝ)*δ) 1 with hm | hm
  · have h := hb n hn t φ hφ δ hδ h₁ y
    rw [add_zero,rpow_one,rpow_zero,mul_one] at h
    refine h.trans ((le_div_iff₀ (by positivity)).mpr ?_)
    have hx : (1+(n:ℝ)*δ)^2 ≤ 4 := by nlinarith [mul_pos hn0 hδ]
    exact (mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ B * (n:ℝ))).trans
      (by nlinarith [mul_pos hE hn0])
  have h := he n hn t φ hφ δ hδ h₁ y
  rw [show (1:ℝ)+ -2 = -1 by norm_num,rpow_neg_one,rpow_neg hδ.le,rpow_two] at h
  refine h.trans ((le_div_iff₀ (by positivity)).mpr ?_)
  have hx : (1+(n:ℝ)*δ)^2 ≤ 4*((n:ℝ)*δ)^2 := by nlinarith
  refine (mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ E * (n:ℝ)⁻¹ * (δ^2)⁻¹)).trans ?_
  field_simp
  nlinarith [mul_pos hB hn0]

theorem moving_heat (hp : -2 ≤ p) (hp' : p < 0) :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, 1 ≤ (n:ℝ) →
      Small (scalarHeat (wave (A n) n)) p (B * (n:ℝ)^(1+p)) := by
  obtain ⟨B,hB,hb⟩ := moving_heat_spatial hA hu hp hp'.le
  exact ⟨2*B,by positivity,fun n hn => by
    rw [mul_assoc]
    exact spatial_small (hb n hn)⟩

theorem moving_scaled (hp : -2 ≤ p) (hp' : p < 0) :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, 1 ≤ (n:ℝ) →
      Small (fun t x => scalarHeat (wave (A n) n) t x / (n:ℝ)) p (B * (n:ℝ)^p) := by
  obtain ⟨B,hB,hb⟩ := moving_heat hA hu hp hp'
  refine ⟨B,hB,fun n hn φ hφ δ hδ hd s y => ?_⟩
  have h := hb n hn φ hφ δ hδ hd s y
  have hn' := zero_lt_one.trans_le hn
  have he : testPair (fun t x => scalarHeat (wave (A n) n) t x / (n:ℝ)) φ δ s y =
      testPair (scalarHeat (wave (A n) n)) φ δ s y / (n:ℝ) := by
    simp only [testPair,div_mul_eq_mul_div,integral_div]
  rw [he,abs_div,abs_of_pos hn']
  refine (div_le_div_of_nonneg_right h hn'.le).trans_eq ?_
  rw [rpow_add hn',rpow_one]
  field_simp

omit hA in
theorem moving_sup :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ (n : ℝ) → ∀ t x,
      |wave (A n) n t x| ≤ C / n := by
  obtain ⟨C,hC,hc⟩ := hu []
  refine ⟨C,hC,fun n hn t x => ?_⟩
  rw [wave,abs_mul,abs_div,abs_of_pos (zero_lt_one.trans_le hn)]
  exact (mul_le_of_le_one_right (by positivity) (abs_cos_le_one _)).trans
    (div_le_div_of_nonneg_right (hc n hn t x) (by positivity))

theorem moving_lower :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, 1 ≤ (n:ℝ) → ∀ t x, |lower (A n) n t x| ≤ B := by
  obtain ⟨B,hB,hb⟩ := hu.dx []
  obtain ⟨D,hD,hd⟩ := moving_sup (hu.heat hA)
  refine ⟨2*B+D,by positivity,fun n hn t x => ?_⟩
  refine (abs_add_le ..).trans (add_le_add ?_ ((hd n hn t x).trans (div_le_self hD.le hn)))
  rw [abs_mul,abs_mul,abs_of_pos zero_lt_two]
  exact (mul_le_of_le_one_right (by positivity) (abs_sin_le_one _)).trans
    (mul_le_mul_of_nonneg_left (hb n hn t x) zero_le_two)

/-- The leading square has mean A²/2. Test the second harmonic after
two applications of the spatial multiplier bound. -/
theorem moving_square_spatial (hp : -1 ≤ p) (hp' : p ≤ 0) :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, 1 ≤ (n:ℝ) → SpatialBound (fun t x =>
      wave (A n) n t x * scalarHeat (wave (A n) n) t x - (A n t x)^2/2)
      p (B * (n:ℝ)^p) := by
  obtain ⟨B,hB,hb⟩ := moving_lower hA hu
  obtain ⟨D,hD,hd⟩ := moving_sup hu
  obtain ⟨E,hE,he⟩ := hu.bounds hA
  refine ⟨(9*E)^2+2*D*B,by positivity,fun n hn => ?_⟩
  have hn0 := zero_lt_one.trans_le hn
  let c : Field := fun _ x => cos (2*n*x)
  have hc : Continuous c.uncurry := continuous_cos.comp (continuous_snd.const_mul _)
  have hc' : SpatialBound c (- -p) (2 * (n:ℝ)^p) := by
    rw [neg_neg]
    exact (cosine (mul_pos zero_lt_two hn0) (by linarith : -2 ≤ p) hp').mono
      (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos hn0 (by linarith) hp') zero_le_two)
  have ha := (hA n hn).smooth.continuous
  obtain ⟨hx,hy⟩ := he n hn
  have h₁ := spatial_multiplier hc' hc hx hy hE (by positivity)
  have h₂ := spatial_multiplier h₁ (ha.mul hc) hx hy hE (by positivity)
  have h₃ := spatial_const_mul h₂ (by norm_num : (0:ℝ) ≤ 1/2)
  rw [neg_neg] at h₃
  have hl : SpatialBound (wave (A n) n * lower (A n) n) p (2 * (D/n * B)) :=
    spatial_bound_nonpos hp' (by positivity) fun t x => (abs_mul _ _).le.trans
      (mul_le_mul (hd n hn t x) (hb n hn t x) (abs_nonneg _) (by positivity))
  have hs := spatial_add_bound h₃ hl ((ha.mul (ha.mul hc)).const_mul _)
    ((wave_band (hA n hn) n).smooth.continuous.mul (lower_continuous (hA n hn) n))
  convert hs.mono (B := ((9*E)^2+2*D*B)*(n:ℝ)^p) ?_ using 1
  · funext t x
    rw [wave_heat (hA n hn) hn0]
    simp only [Pi.add_apply, Pi.mul_apply, lower, wave, c, mul_assoc (2 : ℝ), cos_two_mul]
    field_simp
    ring
  rw [add_mul,show 2*(D/n*B) = 2*D*B*(n:ℝ)^(-1:ℝ) by rw [rpow_neg_one]; ring]
  exact add_le_add (by ring_nf; exact le_rfl)
    (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hn hp) (by positivity))

/-- Integrate the uniform spatial estimate over a parabolic test window. -/
theorem moving_square (hp : -1 ≤ p) (hp' : p < 0) :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, 1 ≤ (n:ℝ) → Small (fun t x =>
      wave (A n) n t x * scalarHeat (wave (A n) n) t x - (A n t x)^2/2)
      p (B * (n:ℝ)^p) := by
  obtain ⟨B,hB,hb⟩ := moving_square_spatial hA hu hp hp'.le
  exact ⟨2*B,by positivity,fun n hn => by
    rw [mul_assoc]
    exact spatial_small (hb n hn)⟩

end GPAM.Six.Osc
