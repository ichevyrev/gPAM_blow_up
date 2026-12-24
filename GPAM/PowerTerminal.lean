module

public import GPAM.PowerFields
public import GPAM.DiagonalBound

/-!
# The order-one estimate for the higher powers

At a fixed truncation the potential is Lipschitz and the driver and
counterterm are bounded. For powers at least two both terms in the
renormalized field contain an increment of the potential. This provides
the diagonal gain needed for reconstruction. The constant here can depend
on the truncation.
-/

@[expose] public section

noncomputable section

open Real GPAM.Reconstruction

namespace GPAM

variable {F f c : ℝ → ℝ} {K : ℝ → ℝ → ℝ}

/-- The fixed truncations are smooth spatially periodic fields bounded in time support. -/
theorem RealBump.truncation_bandKernels (h : RealBump F f c) (n : ℕ) (T : ℝ) :
    BandKernel (truncNoise f n T) ∧ BandKernel (truncPotential F n T) ∧
      BandKernel (truncCounterterm c n T) := by
  obtain ⟨S, hS, _, hs⟩ := truncations_time_support F f c n T
  obtain ⟨R, hr⟩ := hS.isBounded.exists_norm_le
  have he (t : ℝ) (ht : R < |t|) : t ∉ S := fun h ↦ ht.not_ge (hr t h)
  exact ⟨⟨h.smooth_truncNoise n T, truncNoise_periodic f n T, R,
           fun t ht ↦ funext fun x ↦ (hs t (he t ht) x).1⟩,
         ⟨h.smooth_truncPotential n T, truncPotential_periodic F n T, R,
           fun t ht ↦ funext fun x ↦ (hs t (he t ht) x).2.1⟩,
         ⟨h.smooth_truncCounterterm n T, truncCounterterm_periodic c n T, R,
           fun t ht ↦ funext fun x ↦ (hs t (he t ht) x).2.2.1⟩⟩

theorem BandKernel.derivativeBound (h : BandKernel K) :
    ∃ B : ℝ, 0 < B ∧ DerivativeBound K B := by
  obtain ⟨A, hA, ha⟩ := h.dt.bounded
  obtain ⟨B, hB, hb⟩ := h.dx.bounded
  obtain ⟨C, hC, hc⟩ := h.dx.dx.bounded
  exact ⟨A + B + C, by positivity, h.smooth.continuous,
    fun x ↦ (h.time x).differentiable (by simp),
    fun t ↦ (h.space t).of_le (by simp),
    fun t x ↦ (ha t x).trans (by linarith),
    fun t x ↦ (hb t x).trans (by linarith),
    fun t x ↦ (hc t x).trans (by linarith)⟩

theorem RealBump.adjustedPotential_derivativeBound (h : RealBump F f c)
    (hK : BandKernel K) (n : ℕ) (T : ℝ) :
    ∃ B : ℝ, 0 < B ∧ DerivativeBound (adjustedPotential F f K n T) B := by
  obtain ⟨A, hA, ha⟩ := h.adjustedPotential_bounds hK
  obtain ⟨B, hB, hb⟩ := (h.truncation_bandKernels n T).2.1.derivativeBound
  exact ⟨A + B, by positivity, by simpa only [sub_add_cancel] using (ha T n).1.add hb⟩

private theorem abs_pow_increment {Q : ℝ → ℝ → ℝ} {B : ℝ} (hB : 0 < B)
    (hQ : DerivativeBound Q B) {s y t x : ℝ} (ht : |t - s| ≤ 1) (hx : |x - y| ≤ 1)
    {j : ℕ} (hj : 1 ≤ j) :
    |(Q t x - Q s y) ^ j| ≤ (2 * B) ^ (j - 1) * (B * (|t - s| + |x - y|)) := by
  have hd := hQ.increment t x s y
  rw [← mul_add] at hd
  have he := hd.trans ((mul_le_mul_of_nonneg_left (add_le_add ht hx) hB.le).trans_eq
    (by ring : B * (1 + 1) = 2 * B))
  rw [abs_pow, ← pow_sub_one_mul (show j ≠ 0 by omega)]
  exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) he _) hd (abs_nonneg _) (by positivity)

/-- Each higher power gains one order on the diagonal at a fixed truncation. -/
theorem RealBump.power_terminal (h : RealBump F f c) (hK : BandKernel K)
    (T : ℝ) (n k : ℕ) (hk : 2 ≤ k) :
    ∃ D : ℝ, 0 ≤ D ∧ CenteredBound
      (Reconstruction.powerField f c n T (adjustedPotential F f K n T) k) 1 D := by
  let Q := adjustedPotential F f K n T
  obtain ⟨B, hB, hQ⟩ := h.adjustedPotential_derivativeBound hK n T
  obtain ⟨hξ, _, hC⟩ := h.truncation_bandKernels n T
  obtain ⟨A, hA, ha⟩ := hξ.bounded
  obtain ⟨C, hC₀, hc⟩ := hC.bounded
  let M := (2 * B) ^ (k - 1) * B * A + k * (2 * B) ^ (k - 1 - 1) * B * C
  have hM : 0 ≤ M := by unfold M; positivity
  have hz (s y : ℝ) : powerField f c n T Q k s y s y = 0 := by
    simp [powerField, zero_pow (show k ≠ 0 by omega), zero_pow (show k - 1 ≠ 0 by omega)]
  refine ⟨8 * M, by positivity, diagonal_bound hM ?_ hz ?_⟩
  · intro s y
    have hu := hQ.continuous.sub (continuous_const (y := Q s y))
    exact ((hu.pow k).mul hξ.smooth.continuous).sub
      (((hu.pow (k - 1)).const_mul (k : ℝ)).mul hC.smooth.continuous)
  · intro s y t x ht hx
    rw [hz, sub_zero, powerField]
    apply (abs_sub ..).trans
    rw [abs_mul, abs_mul, abs_mul (k : ℝ), abs_of_nonneg (Nat.cast_nonneg k : 0 ≤ (k : ℝ))]
    have h₁ := abs_pow_increment hB hQ ht hx (show 1 ≤ k by omega)
    have h₂ := abs_pow_increment hB hQ ht hx (show 1 ≤ k - 1 by omega)
    refine (add_le_add (mul_le_mul h₁ (ha t x) (abs_nonneg _) (by positivity))
      (mul_le_mul (mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg k)) (hc t x)
        (abs_nonneg _) (by positivity))).trans_eq ?_
    unfold M
    ring

end GPAM
