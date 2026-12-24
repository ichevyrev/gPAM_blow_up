module

public import GPAM.CorrectionPartials
public import GPAM.SpatialSchauder

/-! The oscillatory correction in Lemma 4.2 with moving time support.
Integrating by parts in space gives an extra inverse frequency before
time integration over a strip of length 4n. -/

public section
noncomputable section

open Real Set MeasureTheory
open scoped ContDiff
namespace GPAM.Six.Osc
open Negative

private theorem cosine_slice {f : ℝ → ℝ} {M : ℝ} {n : ℕ}
    (hf : ContDiff ℝ ∞ f) (hM : ∀ y, |deriv f y| ≤ M) (hn : 0 < (n : ℝ)) :
    |∫ y in Icc (0:ℝ) (2*π), f y / n * cos (n*y)| ≤ M * (2*π) / (n:ℝ)^2 := by
  obtain ⟨hd,hc⟩ := contDiff_infty_iff_deriv.mp hf
  let g (y : ℝ) := sin (n*y)
  have hg (y : ℝ) : HasDerivAt g (cos (n*y)*n) y := (hasDerivAt_const_mul (n:ℝ)).sin
  have hc' : Continuous (fun y : ℝ => cos (n*y)*n) := by fun_prop
  have he := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun y _ => (hd y).hasDerivAt) (fun y _ => hg y)
    (hc.continuous.intervalIntegrable 0 (2*π)) (hc'.intervalIntegrable 0 (2*π))
  have hz : g (2*π) = 0 := by simpa [g] using sin_add_nat_mul_two_pi 0 n
  have h₀ : g 0 = 0 := by simp [g]
  simp only [hz,h₀,mul_zero,sub_zero,zero_sub] at he
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le two_pi_pos.le,
    le_div_iff₀' (sq_pos_of_pos hn), ← abs_of_pos (sq_pos_of_pos hn), ← abs_mul,
    ← intervalIntegral.integral_const_mul]
  have hid (y : ℝ) : (n:ℝ)^2 * (f y / n * cos (n*y)) = f y * (cos (n*y)*n) := by
    field_simp
  simp_rw [hid]
  rw [he,abs_neg,← norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M) (fun y _ => ?_)).trans_eq ?_
  · rw [norm_eq_abs,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)).trans (hM y)
  rw [sub_zero,abs_of_pos two_pi_pos]

/-- Every mixed derivative of (L K̂)*vₙ decays at rate O(1/n), including
for envelopes whose time support grows with n. -/
theorem moving_correction {K : Field} {A : ℕ → Field}
    (hK : Remainder K) (hk : BoundedPartials K)
    (hA : ∀ n : ℕ, 1 ≤ (n:ℝ) → BandKernel (A n))
    (hz : ∀ n : ℕ, 1 ≤ (n:ℝ) → ∀ t, 2*(n:ℝ) < |t| → A n t = 0)
    (hu : ∀ q : List Axis, ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, 1 ≤ (n:ℝ) →
      ∀ t x, |mixed q (A n) t x| ≤ B) (q : List Axis) :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, 1 ≤ (n:ℝ) → ∀ t x,
      |mixed q (conv (scalarHeat K) (wave (A n) n)) t x| ≤ B / n := by
  let L := mixed q (scalarHeat K)
  have hL : ContDiff ℝ ∞ L.uncurry := (mixed_control hK.heat.smooth q).1
  obtain ⟨B,hB,hb⟩ := hk.heat hK q
  obtain ⟨D,hD,hd⟩ := hk.heat hK (.space :: q)
  obtain ⟨C,hC,hc⟩ := hu []
  obtain ⟨E,hE,he⟩ := hu [.space]
  let M := D*C + B*E
  refine ⟨4*M*(2*π), by unfold M; positivity, fun n hn t x => ?_⟩
  have hn' := zero_lt_one.trans_le hn
  have hv := wave_band (hA n hn) n
  have heq : mixed q (scalarHeat K) =
      mixed (q ++ [.time]) K - mixed (q ++ [.space,.space]) K := by
    change mixed q (mixed [.time] K - kernelDx (kernelDx K)) = _
    rw [mixed_sub_smooth (hK.mixed_kernel [.time]).smooth hK.dx.dx.smooth]
    simp only [mixed_append,mixed]
  rw [mixed_heat_conv hK hv,← heq,conv]
  let I := Icc (-(2*(n:ℝ))) (2*n)
  let J := Icc (0:ℝ) (2*π)
  let f (p : Point) := L (t-p.1) (x-p.2) * wave (A n) n p.1 p.2
  have hcont : Continuous f :=
    (hL.continuous.comp ((continuous_const (y := (t,x))).sub continuous_id)).mul
      hv.smooth.continuous
  have hi : IntegrableOn f (I ×ˢ J) (volume.prod volume) :=
    hcont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
    (MeasurableSet.univ.prod measurableSet_Icc) (s := I ×ˢ J)
    (fun p hp => ⟨mem_univ _,hp.2⟩) ?_]
  · change |∫ p in I ×ˢ J, f p| ≤ _
    rw [Measure.volume_eq_prod,setIntegral_prod f hi,← norm_eq_abs]
    refine (norm_setIntegral_le_of_norm_le_const (C := M * (2*π) / (n:ℝ)^2)
      isCompact_Icc.measure_lt_top (fun s _ => ?_)).trans_eq ?_
    · let u := fun y => L (t-s) (x-y)
      have hs : ContDiff ℝ ∞ (L (t-s)) := hL.comp (contDiff_const.prodMk contDiff_id)
      have hsu : ContDiff ℝ ∞ u := hs.comp (contDiff_const.sub contDiff_id)
      let w := fun y => u y * A n s y
      have hw : ContDiff ℝ ∞ w := hsu.mul ((hA n hn).space s)
      have hder (y : ℝ) : |deriv w y| ≤ M := by
        unfold w
        rw [deriv_fun_mul (hsu.differentiable (by simp) y)
          (((hA n hn).space s).differentiable (by simp) y)]
        unfold u
        rw [deriv_comp_const_sub]
        refine (abs_add_le ..).trans ?_
        rw [abs_mul,abs_mul,abs_neg]
        exact add_le_add (mul_le_mul (hd _ _) (hc n hn s y) (abs_nonneg _) hD.le)
          (mul_le_mul (hb _ _) (he n hn s y) (abs_nonneg _) hB.le)
      have hform (y : ℝ) : f (s,y) = w y / n * cos (n*y) := by
        simp only [f,w,u,wave]
        ring
      rw [norm_eq_abs]
      simp_rw [hform]
      exact cosine_slice hw hder hn'
    rw [volume_real_Icc_of_le (by linarith)]
    field_simp
    ring
  intro p hp
  have hz' : 2*(n:ℝ) < |p.1| := lt_of_not_ge (fun h => hp.2 ⟨abs_le.mp h,hp.1.2⟩)
  simp [wave,hz _ hn _ hz']

end GPAM.Six.Osc
