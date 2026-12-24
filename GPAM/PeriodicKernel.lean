module

public import GPAM.PeriodicBounds
public import GPAM.PeriodicMass
public import GPAM.PlaneDecay
public import GPAM.MomentKernel

/-!
# The heat splitting on the circle

The full smooth remainder is an absolutely convergent periodisation.
For large times we combine the mass identity with the uniform bound on
the first spatial derivative. This avoids summing a time-dependent
majorant uniformly as time tends to infinity.
-/

@[expose] public section
noncomputable section

open Real Set Filter Topology MeasureTheory
open scoped NNReal ContDiff
namespace GPAM.Moment

variable {χ : Plane → ℝ}

theorem Cutoff.decay (h : Cutoff χ) : Decay (remainder χ) := by
  refine ⟨h.smooth_remainder,fun t => ?_,h.derivative_decay⟩
  obtain ⟨C,hC,hb⟩ := h.decay_on |t| 0
  exact ⟨C,hC,fun x => by simpa only [norm_iteratedFDeriv_zero] using hb t x le_rfl⟩

theorem periodize_eq (f : Plane → ℝ) : (periodize f).uncurry = orbitSum f := by
  ext ⟨t,x⟩
  simp [periodize,orbitSum]

theorem Cutoff.periodic_remainder (h : Cutoff χ) :
    Six.Remainder (periodize (remainder χ)) := by
  refine ⟨by rw [periodize_eq]; exact h.decay.orbit_smooth,periodize_periodic _,fun t ht => ?_⟩
  funext x
  simp [periodize,(causal χ ht.le _).2]

theorem Cutoff.summable_local (h : Cutoff χ) (t x : ℝ) :
    Summable fun n : ℤ => localKernel χ (t,x + (n:ℝ)*(2*π)) := by
  apply summable_of_hasFiniteSupport
  refine (finite_Icc ⌊(-1/4-x)/(2*π)⌋ ⌈(1/4-x)/(2*π)⌉).subset ?_
  intro n hn
  have hs : χ (t,x + (n:ℝ)*(2*π)) ≠ 0 := left_ne_zero_of_mul (show
    localKernel χ (t,x + (n:ℝ)*(2*π)) ≠ 0 from hn)
  have hy : -1/4 ≤ x + (n:ℝ)*(2*π) ∧ x + (n:ℝ)*(2*π) ≤ 1/4 := (h.support hs).2
  have hl := (Int.floor_le ((-1/4-x)/(2*π))).trans ((div_le_iff₀ two_pi_pos).mpr
    (by linarith [hy.1] : -1/4-x ≤ (n:ℝ)*(2*π)))
  have hu := ((le_div_iff₀ two_pi_pos).mpr
    (by linarith [hy.2] : (n:ℝ)*(2*π) ≤ 1/4-x)).trans (Int.le_ceil _)
  exact ⟨by exact_mod_cast hl,by exact_mod_cast hu⟩

theorem Cutoff.splitting (h : Cutoff χ) :
    periodize heat.uncurry = periodize (localKernel χ) + periodize (remainder χ) := by
  funext t x
  have hs := h.decay.summable (t,x)
  simp only [Prod.mk_add_mk,add_zero] at hs
  rw [Pi.add_apply,Pi.add_apply,periodize,periodize,periodize,
    ← (h.summable_local t x).tsum_add hs]
  apply tsum_congr
  intro n
  simp only [remainder,Function.uncurry_apply_pair,add_sub_cancel]

theorem Cutoff.large_time (h : Cutoff χ) {t : ℝ} (ht : 1 ≤ t) :
    periodize (remainder χ) t = periodize heat.uncurry t := by
  have hc : periodize (localKernel χ) t = 0 := by
    funext x
    have hz (y : ℝ) : χ (t,y) = 0 :=
      Function.notMem_support.mp fun ha => (by linarith [(h.support ha).1.2] : False)
    simp [periodize,localKernel,hz]
  rw [h.splitting,Pi.add_apply,hc,zero_add]

private theorem Cutoff.lipschitz (h : Cutoff χ) :
    ∃ B : ℝ, 0 < B ∧ ∀ p q : Plane,
      |orbitSum (remainder χ) p - orbitSum (remainder χ) q| ≤ B * ‖p-q‖ := by
  obtain ⟨B,hB,hb⟩ := h.decay.orbit_derivative_bound 1 one_ne_zero
  have hl : LipschitzWith (⟨B,hB.le⟩ : ℝ≥0) (orbitSum (remainder χ)) := by
    apply lipschitzWith_of_nnnorm_fderiv_le (h.decay.orbit_smooth.differentiable (by simp))
    intro p
    exact NNReal.coe_le_coe.mp (by simpa using! hb p)
  exact ⟨B,hB,hl.norm_sub_le⟩

private theorem Cutoff.bound (h : Cutoff χ) :
    ∃ B : ℝ, 0 < B ∧ ∀ t x : ℝ, |periodize (remainder χ) t x| ≤ B := by
  obtain ⟨B,hB,hb⟩ := h.lipschitz
  rw [← periodize_eq] at hb
  let L := 2*π
  have hl : 0 < L := two_pi_pos
  refine ⟨max B (1/L + B*L),hB.trans_le (le_max_left ..),fun t x => ?_⟩
  rcases le_or_gt t 0 with ht|ht
  · have hz : periodize (remainder χ) t x = 0 := by
      simp [periodize,(causal χ ht _).2]
    rw [hz,abs_zero]
    exact hB.le.trans (le_max_left ..)
  rcases le_or_gt t 1 with ht'|ht'
  · have he := hb (t,x) (0,x)
    have hz : periodize (remainder χ) 0 x = 0 := by
      simp [periodize,(causal χ (le_refl 0) _).2]
    simp only [Function.uncurry_apply_pair,hz,sub_zero,Prod.mk_sub_mk,sub_self,Prod.norm_def,
      norm_zero,max_eq_left ht.le,Real.norm_eq_abs,abs_of_pos ht] at he
    exact (he.trans (mul_le_of_le_one_right hB.le ht')).trans (le_max_left ..)
  obtain ⟨y,hy,he⟩ := periodic_representative (periodize_periodic (remainder χ) t) x
  rw [← he,h.large_time ht'.le]
  have hnon : 0 ≤ periodize heat.uncurry t y :=
    tsum_nonneg fun _ => (heat_pos ht _).le
  rw [abs_of_nonneg hnon]
  have hlow (z : ℝ) (hz : z ∈ Ioc 0 L) :
      periodize heat.uncurry t y - B*L ≤ periodize heat.uncurry t z := by
    have hu := hb (t,y) (t,z)
    simp only [Function.uncurry_apply_pair,h.large_time ht'.le,Prod.mk_sub_mk,sub_self,
      Prod.norm_def,norm_zero,max_eq_right (abs_nonneg (y-z)),Real.norm_eq_abs] at hu
    have he' : |y-z| ≤ L := abs_le.mpr ⟨by linarith [hy.1,hz.2],
      by linarith [show y ≤ L from hy.2,hz.1]⟩
    exact sub_le_comm.mp ((le_abs_self _).trans
      (hu.trans (mul_le_mul_of_nonneg_left he' hB.le)))
  have hi := setIntegral_mono_on (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
    (periodic_heat_integrable t) measurableSet_Ioc hlow
  rw [setIntegral_const,periodic_heat_mass ht,volume_real_Ioc,sub_zero,max_eq_left two_pi_pos.le,
    smul_eq_mul] at hi
  apply le_trans _ (le_max_right ..)
  rw [← sub_le_iff_le_add,le_div_iff₀ hl,mul_comm]
  exact hi

theorem Cutoff.bounded_partials (h : Cutoff χ) :
    Six.BoundedPartials (periodize (remainder χ)) := by
  apply Six.boundedPartials_of_derivatives h.periodic_remainder.smooth
  intro n
  by_cases hn : n = 0
  · subst n
    obtain ⟨B,hB,hb⟩ := h.bound
    exact ⟨B,hB,fun p => by rw [norm_iteratedFDeriv_zero]; exact hb p.1 p.2⟩
  rw [periodize_eq]
  exact h.decay.orbit_derivative_bound n hn

/-- A single splitting on ℝ × 𝕋 meeting the standing assumptions for
the model and all-order estimates. The cutoffs are constructed on the
plane before periodisation. -/
theorem periodic_decomposition (N : ℕ) :
    ∃ χ : Plane → ℝ, Cutoff χ ∧
      periodize heat.uncurry = periodize (localKernel χ) + periodize (remainder χ) ∧
      Six.Remainder (periodize (remainder χ)) ∧ Six.BoundedPartials (periodize (remainder χ)) ∧
      (∀ m n, 2*m+n ≤ N → Integrable (weighted χ m n) ∧ moment χ m n = 0 ∧
        ∀ j, (∫ p : Plane, p.1^m * p.2^n * piece χ j p) = 0) := by
  obtain ⟨χ,h,_,_,_,_,_,_,_,_,hm⟩ := decomposition N
  exact ⟨χ,h,h.splitting,h.periodic_remainder,h.bounded_partials,hm⟩

end GPAM.Moment
