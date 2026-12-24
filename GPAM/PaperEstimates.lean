module

public import GPAM.Regularity
public import GPAM.SpatialTests
public import GPAM.Testing

/-! Quantitative estimates of Lemma 2.1 and §3, using log n for n ≥ 4. -/
public section
noncomputable section

open Real MeasureTheory
open scoped ContDiff
namespace GPAM

variable {F f c : ℝ → ℝ}

private theorem log_factor {x : ℝ} (hx : 2 ≤ x) (q : ℕ) :
    (1 + log x)^q ≤ (1 + (log 2)⁻¹)^q * log x ^ q := by
  have ha := log_pos one_lt_two
  have hb := log_le_log zero_lt_two hx
  rw [← mul_pow]
  apply pow_le_pow_left₀ (by linarith)
  rw [add_mul,one_mul]
  linarith [(le_inv_mul_iff₀ ha).mpr (show log 2 * 1 ≤ log x by linarith)]

theorem modeCoeff_log_bound {k : ℕ} (hk : 0 < k) (q : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, 2 ≤ j → ∀ T t : ℝ,
      |iteratedDeriv q (modeCoeff k j T) t| ≤
        C * 2 ^ j * log ((2 : ℝ) ^ j) ^ (2 * q + 2) := by
  obtain ⟨B,hB,hb⟩ := modeCoeff_deriv_bound hk q
  refine ⟨B * (1+(log 2)⁻¹)^(2*q+2), by positivity, fun j hj T t => ?_⟩
  have hn : (2 : ℝ) ≤ 2 ^ j := le_self_pow₀ (by norm_num) (by omega)
  exact (hb j hj T t).trans ((mul_le_mul_of_nonneg_left (log_factor hn (2*q+2))
    (show 0 ≤ B * 2^j by positivity)).trans_eq (by ring))

/-- The single layer with q time derivatives and k spatial derivatives. -/
theorem jointLayer_log_bound (h : RealBump F f c) (q k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, 2 ≤ j → ∀ T t x : ℝ,
      ‖layer f (iteratedDeriv q (modeCoeff 2 j T)) j k t x‖ ≤
        C * (((2:ℝ)^j)^k / (2:ℝ)^j) * log ((2:ℝ)^j)^(2*q+2) := by
  obtain ⟨B,hB,hb⟩ := jointLayer_bound h 0 q k
  refine ⟨B * (1+(log 2)⁻¹)^(2*q+2), by positivity, fun j hj T t x => ?_⟩
  have hn : (2 : ℝ) ≤ 2 ^ j := le_self_pow₀ (by norm_num) (by omega)
  have he := hb j hj T (t,x)
  rw [norm_iteratedFDeriv_zero,Nat.add_zero,Nat.add_zero,← mul_assoc] at he
  exact he.trans ((mul_le_mul_of_nonneg_left (log_factor hn (2*q+2))
    (show 0 ≤ B * (((2:ℝ)^j)^k / (2:ℝ)^j) by positivity)).trans_eq (by ring))

/-- Lemma 2.1. All estimates are uniform under translation in time. -/
theorem correction_estimates (h : RealBump F f c) :
    (∀ T, ContDiffOn ℝ ∞ (correction f T).uncurry {z | z.1 < T}) ∧
    (∃ C : ℝ, ∀ T t x, ‖correction f T t x‖ ≤ C) ∧
    ∀ m : ℕ, 1 ≤ m → ∃ B : ℝ, 0 < B ∧ ∀ T t, t < T → 4 < radius T t → ∀ x : ℝ,
      ‖iteratedFDeriv ℝ m (correction f T).uncurry (t,x)‖ ≤
        B * radius T t ^ (m-1) * log (radius T t) ^ (2*m+3) := by
  refine ⟨fun T z hz => (correction_smooth h hz z.2).contDiffWithinAt,
    correction_bounded h, fun m hm => ?_⟩
  obtain ⟨B,hB,hb⟩ := correction_derivatives h m hm
  refine ⟨B * (1+(log 2)⁻¹)^(2*m+3), by positivity, fun T t ht hr x => ?_⟩
  have hn : (2 : ℝ) ≤ radius T t := by linarith
  have : 0 < radius T t := by linarith
  exact (hb T t ht hr x).trans ((mul_le_mul_of_nonneg_left (log_factor hn (2*m+3))
    (show 0 ≤ B * radius T t ^ (m-1) by positivity)).trans_eq (by ring))

/-- The spatial oscillation estimate in the proof of Proposition 3.2,
for an arbitrary smooth periodic profile with mean zero. -/
theorem mean_zero_spatial {g : ℝ → ℝ} (hp : Function.Periodic g (2*π))
    (hg : ContDiff ℝ ∞ g) (hz : (∫ x in (0:ℝ)..2*π, g x) = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ n δ : ℝ, 0 < n → 0 < δ → ∀ y φ, UnitSlice φ →
      |spatialPair (fun x => g (n*x)) φ δ y| ≤ C * min 1 ((δ*n)^2)⁻¹ ∧
      ∀ θ : ℝ, 0 < θ → θ < 2 → min 1 ((δ*n)^2)⁻¹ ≤ (δ*n)^(-θ) := by
  obtain ⟨G,hG,hpG,hdG,_⟩ := exists_bounded_periodic_primitive two_pi_pos.ne' hp hg hz
  let a := (∫ x in (0:ℝ)..2*π, G x) / (2*π)
  let H := fun x => a - G x
  have hh : ContDiff ℝ ∞ H := contDiff_const.sub hG
  have he : (∫ x in (0:ℝ)..2*π, H x) = 0 := by
    unfold H a
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      (hG.continuous.intervalIntegrable _ _),intervalIntegral.integral_const,sub_zero,
      smul_eq_mul,mul_div_cancel₀ _ two_pi_pos.ne', sub_self]
  obtain ⟨P,hP,_,hdP,B,_,hb⟩ := exists_bounded_periodic_primitive two_pi_pos.ne'
    (fun x => by simp only [H,hpG x]) hh he
  have hid (x : ℝ) : g x = -deriv (deriv P) x := by
    rw [show deriv P = H from funext fun y => (hdP y).deriv]
    simp only [H, ((hdG x).const_sub a).deriv, neg_neg]
  obtain ⟨A,hA,ha⟩ := periodic_abs_bound two_pi_pos.ne' hp hg.continuous
  have hC := hA.trans_le (le_max_left A B)
  refine ⟨2 * max A B, by positivity, fun n δ hn hd y φ hφ => ⟨?_,?_⟩⟩
  · have hs := hφ.smooth_testSlice δ y
    have hc := hφ.compact_testSlice hd y
    have hs' : ContDiff ℝ 1 (deriv (testSlice δ y φ)) := hs.deriv'
    have hI := abs_integral_dilate_le_min 2 hC.le (fun x => (ha x).trans (le_max_left _ _))
      (fun x => (hb x).trans (le_max_right _ _)) hn hd zero_le_two
      (hs.continuous.integrable_of_hasCompactSupport hc)
      (hs'.continuous_deriv_one.integrable_of_hasCompactSupport hc.deriv.deriv)
      (hφ.integral_testSlice hd y) (hφ.integral_deriv_deriv_testSlice hd y)
      (integral_neg_deriv_deriv_dilate hP hid hs hc n)
    rw [spatialPair_eq hd, abs_mul,abs_of_pos (sq_pos_of_pos hd)]
    exact (mul_le_mul_of_nonneg_left hI (sq_nonneg δ)).trans_eq (by field_simp)
  intro θ hθ ht
  rcases le_total (δ*n) 1 with h|h
  · exact (min_le_left _ _).trans (one_le_rpow_of_pos_of_le_one_of_nonpos
      (mul_pos hd hn) h (by linarith))
  refine (min_le_right _ _).trans ?_
  rw [← rpow_natCast, ← rpow_neg (mul_pos hd hn).le]
  exact rpow_le_rpow_of_exponent_le h (by norm_num; linarith)

end GPAM
