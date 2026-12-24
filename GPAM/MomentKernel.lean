module

public import GPAM.MomentBounds

/-! # A causal heat kernel decomposition with arbitrary finite cancellation

The kernel pieces have the required order-two regularising estimates in
parabolic dimension three. The reconstruction of the singular kernel holds
both pointwise and against continuous compactly supported tests.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Real Set Topology
open scoped ContDiff

namespace GPAM.Moment

variable {χ : Plane → ℝ}

theorem Cutoff.piece_integrable (h : Cutoff χ) (j : ℕ) :
    Integrable (piece χ j) :=
  (h.piece_smooth j).continuous.integrable_of_hasCompactSupport (h.piece_compact j)

theorem Cutoff.piece_mass (h : Cutoff χ) (j : ℕ) :
    (∫ p, ‖piece χ j p‖) = (4:ℝ)⁻¹^j * ∫ p, ‖piece χ 0 p‖ := by
  have ha := (h.piece_integrable j).norm
  have hb := (h.piece_integrable 0).norm
  rw [Measure.volume_eq_prod] at ha hb
  rw [Measure.volume_eq_prod,integral_prod _ ha,integral_prod _ hb]
  have hx (t : ℝ) : (∫ x, ‖piece χ j (t,x)‖) = ∫ y, ‖piece χ 0 (4^j*t,y)‖ := by
    simp only [piece_scale χ j,scale,norm_mul,Real.norm_eq_abs,
      abs_of_pos (by positivity : 0 < (2:ℝ)^j),integral_const_mul]
    rw [Measure.integral_comp_mul_left (fun y => |piece χ 0 (4^j*t,y)|) ((2:ℝ)^j),
      abs_of_pos (by positivity),smul_eq_mul,mul_inv_cancel_left₀ (by positivity)]
  simp_rw [hx]
  rw [Measure.integral_comp_mul_left (fun t => ∫ y, ‖piece χ 0 (t,y)‖) ((4:ℝ)^j),
    abs_of_pos (by positivity),smul_eq_mul,inv_pow]

theorem Cutoff.test_sum (h : Cutoff χ) (φ : Plane → ℝ) (hc : Continuous φ)
    (hk : HasCompactSupport φ) :
    HasSum (fun j => ∫ p, φ p * piece χ j p) (∫ p, φ p * localKernel χ p) := by
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuous hc
  have hi (j : ℕ) : Integrable (fun p => φ p * piece χ j p) :=
    (h.piece_integrable j).bdd_mul hc.aestronglyMeasurable (ae_of_all _ hB)
  have hs : Summable (fun j => ∫ p, ‖φ p * piece χ j p‖) := by
    have hg := ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 4⁻¹)
      (by norm_num)).mul_right (∫ p, ‖piece χ 0 p‖)).mul_left B
    refine Summable.of_nonneg_of_le (fun j => integral_nonneg (fun _ => norm_nonneg _))
      (fun j => ?_) hg
    rw [← h.piece_mass,← integral_const_mul]
    apply integral_mono (hi j).norm ((h.piece_integrable j).norm.const_mul B)
    intro p
    simp only [norm_mul]
    exact mul_le_mul_of_nonneg_right (hB p) (norm_nonneg _)
  have he (p : Plane) : (∑' j, φ p * piece χ j p) = φ p * localKernel χ p :=
    ((h.sum_pieces p).mul_left (φ p)).tsum_eq
  simpa only [he] using hasSum_integral_of_summable_integral_norm hi hs

/-- The order through which all parabolic polynomial moments vanish is
arbitrary. Applying the theorem with N = 3 gives the order used in §3. -/
theorem decomposition (N : ℕ) :
    ∃ χ : Plane → ℝ, Cutoff χ ∧
      (∀ p : Plane, heat p.1 p.2 = localKernel χ p + remainder χ p) ∧
      ContDiff ℝ ∞ (remainder χ) ∧ HasCompactSupport (localKernel χ) ∧
      (∀ t ≤ 0, ∀ x, localKernel χ (t,x) = 0 ∧ remainder χ (t,x) = 0) ∧
      (∀ p, HasSum (fun j => piece χ j p) (localKernel χ p)) ∧
      (∀ φ : Plane → ℝ, Continuous φ → HasCompactSupport φ →
        HasSum (fun j => ∫ p, φ p * piece χ j p) (∫ p, φ p * localKernel χ p)) ∧
      (∀ j, ContDiff ℝ ∞ (piece χ j) ∧ HasCompactSupport (piece χ j) ∧
        (piece χ j =ᶠ[𝓝 0] 0) ∧
        ∀ p : Plane, piece χ j p ≠ 0 → 0 < p.1 ∧ √|p.1| + |p.2| ≤ (2:ℝ)⁻¹^j) ∧
      (∀ as : List Axis, ∃ B : ℝ, 0 < B ∧ ∀ j p,
        |mixed (piece χ j) as p| ≤ B * (2:ℝ)^(j*(1+weight as))) ∧
      (∀ m n, 2*m+n ≤ N → Integrable (weighted χ m n) ∧ moment χ m n = 0 ∧
        ∀ j, (∫ p : Plane, p.1^m * p.2^n * piece χ j p) = 0) := by
  obtain ⟨χ,h,hz⟩ := exists_cutoff (N+1)
  exact ⟨χ,h,fun p => by simp [remainder],h.smooth_remainder,h.compact,fun _ => causal χ,
    h.sum_pieces,h.test_sum,fun j => ⟨h.piece_smooth j,h.piece_compact j,h.piece_near j,
      fun _ => h.piece_support j⟩,h.derivative_estimate,
    fun m n hm => ⟨h.integrable m n,hz m n (Nat.lt_succ_iff.mpr hm),
      h.piece_moment (hz m n (Nat.lt_succ_iff.mpr hm))⟩⟩

end GPAM.Moment
