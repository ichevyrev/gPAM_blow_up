module

public import GPAM.HeatModes
public import GPAM.Multiplier

/-! Classical derivative bounds on the difference of the full heat
potential and the spatial potential, frequency by frequency. -/

@[expose] public section
noncomputable section

open Real Filter Set Topology
open scoped ContDiff
namespace GPAM.Heat

def part (F a : ℝ → ℝ) (j l : ℕ) (t x : ℝ) : ℝ :=
  ∑' m, term F a j l m t x

structure Control (a : ℝ → ℝ) (M : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ a
  compact : HasCompactSupport a
  zero : ∀ s, |a s| ≤ M
  first : ∀ s, |deriv a s| ≤ M
  second : ∀ s, |deriv (deriv a) s| ≤ M

variable {F f c a : ℝ → ℝ} {M : ℝ} {l : ℕ}

theorem smooth_base (h : RealBump F f c) : ContDiff ℝ ∞ (base F) :=
  Complex.ofRealCLM.contDiff.comp (per_smooth h.support_F h.smooth_F)

theorem periodic_base (F : ℝ → ℝ) : Function.Periodic (base F) (2 * π) :=
  (per_periodic F).comp Complex.ofReal

theorem majorant (h : RealBump F f c) (M : ℝ) :
    Summable fun m => M * ‖coeff (base F) m‖ :=
  (coeff_summable (smooth_base h) (periodic_base F)).norm.mul_left M

theorem parts_sum (h : RealBump F f c) (ha : Control a M)
    (j : ℕ) (hl : l ≤ 2) (t x : ℝ) :
    HasSum (fun m => term F a j l m t x) (part F a j l t x) :=
  (Summable.of_norm_bounded (majorant h M)
    (fun m => term_bound F ha.zero ha.first hl j m t x)).hasSum

theorem part_continuous (h : RealBump F f c) (ha : Control a M) (j : ℕ) (hl : l ≤ 2) :
    Continuous (part F a j l).uncurry := by
  refine continuous_tsum (f := fun m (z : ℝ × ℝ) => term F a j l m z.1 z.2)
    (fun m => ?_) (majorant h M) (fun m z => term_bound F ha.zero ha.first hl j m z.1 z.2)
  have ht := continuous_iff_continuousAt.mpr fun t =>
    (adjustment_deriv ha.smooth ha.compact (frequency j m) t).continuousAt
  have hx := continuous_iff_continuousAt.mpr fun x =>
    (spatial_deriv (coeff (base F) m) (frequency j m) l x).continuousAt
  exact (ht.comp continuous_fst).mul (hx.comp continuous_snd)

theorem part_space (h : RealBump F f c) (ha : Control a M)
    (j : ℕ) (hl : l+1 ≤ 2) (t x : ℝ) :
    HasDerivAt (part F a j l t) (part F a j (l+1) t x) x := by
  exact hasDerivAt_tsum (g := fun m => term F a j l m t)
    (g' := fun m => term F a j (l+1) m t) (majorant h M)
    (fun m y => (spatial_deriv _ _ _ y).const_mul _)
    (fun m => term_bound F ha.zero ha.first hl j m t)
    (parts_sum h ha j (by omega : l ≤ 2) t x).summable x

theorem part_time (h : RealBump F f c) (ha : Control a M) (j : ℕ) (t x : ℝ) :
    HasDerivAt (fun s => part F a j 0 s x) (part F (deriv a) j 0 t x) t := by
  exact hasDerivAt_tsum (g := fun m s => term F a j 0 m s x)
    (g' := fun m s => term F (deriv a) j 0 m s x) (majorant h M)
    (fun m s => (adjustment_deriv ha.smooth ha.compact _ s).mul_const _)
    (fun m s => term_bound F ha.first ha.second (by decide : 0 ≤ 2) j m s x)
    (parts_sum h ha j (by decide : 0 ≤ 2) t x).summable t

theorem abs_part (h : RealBump F f c) (h₀ : ∀ s, |a s| ≤ M) (h₁ : ∀ s, |deriv a s| ≤ M)
    (j : ℕ) (hl : l ≤ 2) (t x : ℝ) :
    |part F a j l t x| ≤ M * ∑' m, ‖coeff (base F) m‖ := by
  have hb (m : ℤ) := term_bound F h₀ h₁ hl j m t x
  rw [← Real.norm_eq_abs, ← tsum_mul_left]
  exact (Summable.of_norm_bounded (majorant h M) hb).hasSum.norm_le_of_bounded
    (majorant h M).hasSum hb

theorem part_bound (h : RealBump F f c) (ha : Control a M) (j : ℕ) :
    DerivativeBound (part F a j 0) (M * ∑' m, ‖coeff (base F) m‖) := by
  have dx (t : ℝ) := funext fun x => (part_space h ha j (by decide : 0+1 ≤ 2) t x).deriv
  have dxx (t : ℝ) := funext fun x => (part_space h ha j (by decide : 1+1 ≤ 2) t x).deriv
  refine ⟨part_continuous h ha j (by decide),
    fun x t => (part_time h ha j t x).differentiableAt, ?_, ?_, ?_, ?_⟩
  · intro t
    rw [show (2 : ℕ∞ω) = 1 + 1 by norm_num, contDiff_succ_iff_deriv, dx t,
      contDiff_one_iff_deriv, dxx t]
    exact ⟨fun x => (part_space h ha j (by decide) t x).differentiableAt, by simp,
      fun x => (part_space h ha j (by decide) t x).differentiableAt,
      (part_continuous h ha j (by decide : 2 ≤ 2)).comp (continuous_const.prodMk continuous_id)⟩
  · intro t x
    rw [(part_time h ha j t x).deriv]
    exact abs_part h ha.first ha.second j (by decide) t x
  · intro t x
    rw [dx t]
    exact abs_part h ha.zero ha.first j (by decide) t x
  · intro t x
    rw [dx t, dxx t]
    exact abs_part h ha.zero ha.first j (by decide) t x

theorem part_heat (h : RealBump F f c) (ha : Control a M) (j : ℕ) (t x : ℝ) :
    deriv (fun s => part F a j 0 s x) t - deriv (deriv (part F a j 0 t)) x =
      -deriv a t * per F (2^j * x) := by
  rw [(part_time h ha j t x).deriv, show deriv (part F a j 0 t) = part F a j 1 t from
    funext fun y => (part_space h ha j (by decide : 0+1 ≤ 2) t y).deriv,
    (part_space h ha j (by decide : 1+1 ≤ 2) t x).deriv]
  have hs := (Summable.of_norm_bounded (majorant h M)
    (fun m => term_bound F ha.first ha.second (by decide : 0 ≤ 2) j m t x)).hasSum
  refine (hs.sub (parts_sum h ha j (by decide : 2 ≤ 2) t x)).unique ?_
  have hi := (hasSum_coeff (smooth_base h) (periodic_base F) (2^j * x)).mapL Complex.reCLM
  convert hi.mul_left (-deriv a t) using 1
  funext m
  rw [term, term, spatial_second, ← adjustment_heat ha.smooth ha.compact (frequency j m)]
  simp only [spatial, pow_zero, mul_one, Complex.reCLM_apply, frequency, mul_assoc]
  ring
  rfl

end GPAM.Heat
