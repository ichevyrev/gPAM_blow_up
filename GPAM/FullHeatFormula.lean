module

public import GPAM.Duhamel
public import GPAM.SmoothPotential

/-! # The causal Gaussian formula

At every finite cutoff the Fourier construction agrees with the convolution
of the driver with the full periodic heat kernel. The time origin is common
to all cutoffs and the identity holds even beyond the explosion time. -/

public section
noncomputable section

open Real MeasureTheory
open scoped ContDiff

namespace GPAM

private theorem shifted_heat {u : ℝ → ℝ → ℝ} (hu : ContDiff ℝ ∞ u.uncurry)
    (a t x : ℝ) :
    heat (fun s y => (u (a+s) y : ℂ)) t x = (scalarHeat u (a+t) x : ℂ) := by
  have ht : ContDiff ℝ ∞ (fun s => u s x) :=
    hu.comp (contDiff_id.prodMk contDiff_const)
  have hx : ContDiff ℝ ∞ (u (a+t)) :=
    hu.comp (contDiff_const.prodMk contDiff_id)
  have hd : deriv (fun y => (u (a+t) y : ℂ)) =
      fun y => Complex.ofReal (deriv (u (a+t)) y) :=
    funext fun y => (hx.differentiable (by simp) y).hasDerivAt.ofReal_comp.deriv
  rw [heat, scalarHeat, Complex.ofReal_sub, hd,
    deriv_comp_const_add (fun s => (u s x : ℂ)) a t,
    (ht.differentiable (by simp) (a+t)).hasDerivAt.ofReal_comp.deriv,
    ((contDiff_infty_iff_deriv.mp hx).2.differentiable (by simp) x).hasDerivAt.ofReal_comp.deriv]

/-- Every sufficiently early start time works in the Gaussian representation. -/
theorem heat_formula_from_zero {u : ℝ → ℝ → ℝ} (hu : ContDiff ℝ ∞ u.uncurry)
    (hp : ∀ t, Function.Periodic (u t) (2 * π)) {a : ℝ} (ha : ∀ y, u a y = 0)
    (t : ℝ) (ht : 0 ≤ t) (x : ℝ) :
    (u (a+t) x : ℂ) = ∫ s in (0:ℝ)..t,
      heatAverage (t-s) (fun y => (scalarHeat u (a+s) y : ℂ)) x := by
  let v (s y : ℝ) : ℂ := u (a+s) y
  have hv : ContDiff ℝ ∞ v.uncurry :=
    Complex.ofRealCLM.contDiff.comp
      (hu.comp ((contDiff_const.add contDiff_fst).prodMk contDiff_snd))
  have hvp (s : ℝ) : Function.Periodic (v s) (2 * π) := (hp (a+s)).comp Complex.ofReal
  have h0 : heatAverage t (v 0) x = 0 := by simp [heatAverage, v, ha]
  have hsrc : heat v = fun s y => (scalarHeat u (a+s) y : ℂ) :=
    funext fun s => funext (shifted_heat hu a s)
  have he := (smooth_mild (T := t+1) hv.contDiffOn hvp).duhamel t ⟨ht, by linarith⟩ x
  rw [h0, zero_add, hsrc] at he
  exact he

theorem RealBump.heat_formula {F f c : ℝ → ℝ} (h : RealBump F f c) (T : ℝ) :
    ∃ a : ℝ, a < T ∧ (∀ t ≤ a, ∀ n x, heatPotential F n T t x = 0) ∧
      ∀ n (t : ℝ), 0 ≤ t → ∀ x, (heatPotential F n T (a+t) x : ℂ) =
        ∫ s in (0:ℝ)..t, heatAverage (t-s) (fun y => (truncNoise f n T (a+s) y : ℂ)) x := by
  obtain ⟨b, hb, hz⟩ := heatPotential_zero F T
  have ha : b-1 < b := sub_lt_self _ zero_lt_one
  refine ⟨b-1, ha.trans hb, fun t ht => hz t (ht.trans_lt ha), ?_⟩
  intro n t ht x
  have he := heat_formula_from_zero (h.smooth_heatPotential n T) (heatPotential_periodic F n T)
    (hz _ ha n) t ht x
  simp_rw [h.heatPotential_eq] at he
  exact he

end GPAM
