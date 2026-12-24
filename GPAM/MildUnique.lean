module

public import GPAM.Gaussian
import all GPAM.UniquenessEquation

/-!
# Uniqueness for the periodic Duhamel equation

On each shorter closed cylinder the reaction is Lipschitz on the two
solution images. At a maximum of the exponentially weighted difference,
the heat contraction and time integration force that maximum to vanish.
No spatial or temporal derivatives of the solutions are needed.
-/

public section
noncomputable section

open Real Set MeasureTheory

namespace GPAM.Mild

variable {u v f h : ℝ → ℝ → ℂ} {S : ℝ} {a : ℝ → ℂ}

/-- Integrating the exponential majorant leaves the initial weight `M`
as a strict gain whenever the maximum is positive. -/
private theorem integral_bound {F : ℝ → ℂ} {t k M : ℝ} (ht : 0 ≤ t)
    (hF : ∀ s ∈ Icc 0 t, ‖F s‖ ≤ k * exp (k * s) * M) :
    ‖∫ s in (0 : ℝ)..t, F s‖ ≤ exp (k * t) * M - M := by
  have hi : IntervalIntegrable (fun s ↦ k * exp (k * s) * M) volume 0 t :=
    (show Continuous (fun s ↦ k * exp (k * s) * M) by fun_prop).intervalIntegrable _ _
  apply (intervalIntegral.norm_integral_le_of_norm_le ht
    (Filter.Eventually.of_forall fun s hs ↦ hF s (Ioc_subset_Icc_self hs)) hi).trans_eq
  have hd (s : ℝ) : HasDerivAt (fun r ↦ exp (k * r) * M) (k * exp (k * s) * M) s := by
    simpa only [mul_comm (exp (k * s)) k] using
      ((hasDerivAt_const_mul (x := s) k).exp.mul_const M)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s) hi,
    mul_zero, exp_zero, one_mul]

private theorem weighted_max {b : ℝ} (hu : Mild u S a f) (hv : Mild v S a h)
    (hb : b ∈ Ico 0 S) (k : ℝ) :
    ∃ t ∈ Icc 0 b, ∃ x ∈ Icc 0 (2 * π), ∀ s ∈ Icc 0 b, ∀ y ∈ Icc 0 (2 * π),
      exp (-(k * s)) * ‖u s y - v s y‖ ≤ exp (-(k * t)) * ‖u t x - v t x‖ := by
  let A := Icc 0 b ×ˢ Icc 0 (2 * π)
  have ha : A ⊆ {p : ℝ × ℝ | p.1 ∈ Ico 0 S} :=
    fun p hp ↦ ⟨hp.1.1, hp.1.2.trans_lt hb.2⟩
  have hc : ContinuousOn (fun p : ℝ × ℝ ↦ exp (-(k * p.1)) * ‖u p.1 p.2 - v p.1 p.2‖) A :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_fst).neg).continuousOn.mul
      ((hu.continuous.mono ha).sub (hv.continuous.mono ha)).norm
  have hn : A.Nonempty := ⟨(0,0), ⟨le_rfl, hb.1⟩, le_rfl, two_pi_pos.le⟩
  obtain ⟨⟨t,x⟩, htx, hm⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn hn hc
  exact ⟨t, htx.1, x, htx.2, fun s hs y hy ↦ hm (show (s,y) ∈ A from ⟨hs,hy⟩)⟩

private theorem solution_equal {b k M : ℝ} (hu : Mild u S a f) (hv : Mild v S a h)
    (hb : b ∈ Ico 0 S) (hM : M ≤ 0)
    (hm : ∀ y ∈ Icc 0 (2 * π), exp (-(k * b)) * ‖u b y - v b y‖ ≤ M) :
    u b = v b := by
  funext x
  obtain ⟨y,hy,he⟩ := periodic_representative ((hu.periodic b hb).sub (hv.periodic b hb)) x
  apply sub_eq_zero.mp
  change u b y - v b y = u b x - v b x at he
  rw [← he]
  exact norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right ((hm y hy).trans hM) (exp_pos _))

private theorem duhamel_bound (hu : Mild u S a f) (hv : Mild v S a h)
    (hf : ContinuousOn f.uncurry {p | p.1 ∈ Ico 0 S})
    (hh : ContinuousOn h.uncurry {p | p.1 ∈ Ico 0 S})
    (hpf : ∀ t ∈ Ico 0 S, Function.Periodic (f t) (2 * π))
    (hph : ∀ t ∈ Ico 0 S, Function.Periodic (h t) (2 * π))
    {t k M : ℝ} (ht : t ∈ Ico 0 S) (x : ℝ)
    (hd : ∀ s ∈ Icc 0 t, ∀ y, ‖f s y - h s y‖ ≤ k * exp (k * s) * M) :
    ‖u t x - v t x‖ ≤ exp (k * t) * M - M := by
  have hs : Icc 0 t ⊆ Ico 0 S := fun _ h ↦ ⟨h.1, h.2.trans_lt ht.2⟩
  have hs' : {p : ℝ × ℝ | p.1 ∈ Icc 0 t} ⊆ {p | p.1 ∈ Ico 0 S} := fun _ hp ↦ hs hp
  have hi := heatAverage_continuous (hf.mono hs') (fun s h ↦ hpf s (hs h)) x
  have hj := heatAverage_continuous (hh.mono hs') (fun s h ↦ hph s (hs h)) x
  rw [hu.duhamel t ht x, hv.duhamel t ht x, add_sub_add_left_eq_sub,
    ← intervalIntegral.integral_sub (hi.intervalIntegrable_of_Icc ht.1)
      (hj.intervalIntegrable_of_Icc ht.1)]
  apply integral_bound ht.1
  intro s hst
  have he : Continuous (fun y : ℝ ↦ (s,y)) := continuous_const.prodMk continuous_id
  exact heatAverage_dist (hf.comp_continuous he (fun _ ↦ hs hst))
    (hh.comp_continuous he (fun _ ↦ hs hst)) (hpf s (hs hst)) (hph s (hs hst))
    (hd s hst) _ _

/-- Uniqueness under a reaction estimate on each shorter periodic cylinder.
The constant may depend on the cylinder and on the two solutions. -/
theorem unique_of_lipschitz (hu : Mild u S a f) (hv : Mild v S a h)
    (hf : ContinuousOn f.uncurry {p | p.1 ∈ Ico 0 S})
    (hh : ContinuousOn h.uncurry {p | p.1 ∈ Ico 0 S})
    (hpf : ∀ t ∈ Ico 0 S, Function.Periodic (f t) (2 * π))
    (hph : ∀ t ∈ Ico 0 S, Function.Periodic (h t) (2 * π))
    (hL : ∀ b ∈ Ico 0 S, ∃ L : ℝ, ∀ t ∈ Icc 0 b, ∀ x ∈ Icc 0 (2 * π),
      ‖f t x - h t x‖ ≤ L * ‖u t x - v t x‖) :
    ∀ b ∈ Ico 0 S, u b = v b := by
  intro b hb
  obtain ⟨L, hL⟩ := hL b hb
  let k := max L 0
  have hk : 0 ≤ k := le_max_right _ _
  obtain ⟨t, ht, x, _, hm⟩ := weighted_max hu hv hb k
  let M := exp (-(k * t)) * ‖u t x - v t x‖
  have ht' : t ∈ Ico 0 S := ⟨ht.1, ht.2.trans_lt hb.2⟩
  have hd (s : ℝ) (hs : s ∈ Icc 0 t) (y : ℝ) :
      ‖f s y - h s y‖ ≤ k * exp (k * s) * M := by
    have hs' : s ∈ Ico 0 S := ⟨hs.1, hs.2.trans_lt ht'.2⟩
    have hsb : s ∈ Icc 0 b := ⟨hs.1, hs.2.trans ht.2⟩
    obtain ⟨z,hz,he⟩ := periodic_representative ((hpf s hs').sub (hph s hs')) y
    change f s z - h s z = f s y - h s y at he
    have hw := hm s hsb z hz
    rw [exp_neg] at hw
    rw [← he, mul_assoc]
    exact (hL s hsb z hz).trans (mul_le_mul (le_max_left _ _)
      ((inv_mul_le_iff₀ (exp_pos _)).mp hw) (norm_nonneg _) hk)
  have hu' := duhamel_bound hu hv hf hh hpf hph ht' x hd
  have he : exp (k * t) * M = ‖u t x - v t x‖ := by
    unfold M
    rw [exp_neg, mul_inv_cancel_left₀ (exp_pos _).ne']
  rw [he] at hu'
  exact solution_equal hu hv hb (show M ≤ 0 by linarith only [hu'])
    (hm b ⟨hb.1, le_rfl⟩)

variable {ξ C : ℝ → ℝ → ℝ} {g : ℂ → ℂ}

private theorem reaction_continuous (hu : ContinuousOn u.uncurry {p | p.1 ∈ Ico 0 S})
    (hξ : ContinuousOn ξ.uncurry {p | p.1 ∈ Ico 0 S})
    (hC : ContinuousOn C.uncurry {p | p.1 ∈ Ico 0 S}) (hg : ContDiff ℝ 2 g) :
    ContinuousOn (reaction ξ C g u).uncurry {p | p.1 ∈ Ico 0 S} := by
  have hG : ContDiff ℝ 1 (fun w ↦ fderiv ℝ g w (g w)) :=
    (hg.fderiv_right (by norm_num)).clm_apply (hg.of_le one_le_two)
  exact (hξ.smul (hg.continuous.comp_continuousOn hu)).sub
    (hC.smul (hG.continuous.comp_continuousOn hu))

private theorem reaction_periodic {t : ℝ} (hu : Function.Periodic (u t) (2 * π))
    (hξ : Function.Periodic (ξ t) (2 * π)) (hC : Function.Periodic (C t) (2 * π)) :
    Function.Periodic (reaction ξ C g u t) (2 * π) := by
  intro x
  simp only [reaction, hu x, hξ x, hC x]

/-- Continuous mild solutions for the smooth renormalised equation with
the same initial data agree throughout their common time interval. -/
theorem unique (hu : Mild u S a (reaction ξ C g u)) (hv : Mild v S a (reaction ξ C g v))
    (hξ : ContinuousOn ξ.uncurry {p | p.1 ∈ Ico 0 S})
    (hC : ContinuousOn C.uncurry {p | p.1 ∈ Ico 0 S})
    (hpξ : ∀ t ∈ Ico 0 S, Function.Periodic (ξ t) (2 * π))
    (hpC : ∀ t ∈ Ico 0 S, Function.Periodic (C t) (2 * π))
    (hg : ContDiff ℝ 2 g) : ∀ b ∈ Ico 0 S, u b = v b := by
  refine unique_of_lipschitz hu hv (reaction_continuous hu.continuous hξ hC hg)
    (reaction_continuous hv.continuous hξ hC hg)
    (fun t ht ↦ reaction_periodic (hu.periodic t ht) (hpξ t ht) (hpC t ht))
    (fun t ht ↦ reaction_periodic (hv.periodic t ht) (hpξ t ht) (hpC t ht)) ?_
  intro b hb
  let A := Icc 0 b ×ˢ Icc 0 (2 * π)
  have hA : IsCompact A := isCompact_Icc.prod isCompact_Icc
  have ha : A ⊆ {p : ℝ × ℝ | p.1 ∈ Ico 0 S} :=
    fun p hp ↦ ⟨hp.1.1, hp.1.2.trans_lt hb.2⟩
  have hu' := hu.continuous.mono ha
  have hv' := hv.continuous.mono ha
  have hg' := hg.of_le one_le_two
  have hG : ContDiff ℝ 1 (fun w ↦ fderiv ℝ g w (g w)) :=
    (hg.fderiv_right (by norm_num)).clm_apply hg'
  obtain ⟨L,hl⟩ := PeriodicClassical.reaction_bound hA hu' hv' (hξ.mono ha) hg'
  obtain ⟨M,hm⟩ := PeriodicClassical.reaction_bound hA hu' hv' (hC.mono ha) hG
  refine ⟨L + M, fun t ht x hx ↦ ?_⟩
  have htx : (t,x) ∈ A := ⟨ht,hx⟩
  rw [reaction, reaction, sub_sub_sub_comm, add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (hl _ htx) (hm _ htx))

end GPAM.Mild
