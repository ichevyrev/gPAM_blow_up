module

public import GPAM.UniquenessEquation
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Periodic heat averages on the spatial cover

We keep the integrating Gaussian fixed, so the same formula also gives
the identity operator at time zero.
-/

@[expose] public section
noncomputable section

open Real Set MeasureTheory

namespace GPAM

def density (z : ℝ) : ℝ := (√π)⁻¹ * exp (-1 * z^2)

def heatAverage (h : ℝ) (u : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ z : ℝ, density z • u (x + 2 * √h * z)

theorem density_pos (z : ℝ) : 0 < density z := by unfold density; positivity

theorem density_integrable : Integrable density :=
  (integrable_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1)).const_mul _

theorem density_mass : (∫ z, density z) = 1 := by
  unfold density
  rw [integral_const_mul, integral_gaussian, div_one, inv_mul_cancel₀ (by positivity)]

theorem density_moment : Integrable (fun z : ℝ => density z * |z|) := by
  have he : (fun z : ℝ => density z * |z|) =
      fun z => (√π)⁻¹ * |z * exp (-1 * z^2)| := by
    funext z
    rw [abs_mul, abs_of_pos (exp_pos _), density]
    ring
  rw [he]
  exact (integrable_mul_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1)).abs.const_mul _

@[simp] theorem heatAverage_zero (u : ℝ → ℂ) (x : ℝ) : heatAverage 0 u x = u x := by
  simp only [heatAverage, sqrt_zero, mul_zero, zero_mul, add_zero, integral_smul_const,
    density_mass, one_smul]

/-- The nonlinearity of the smooth renormalised problem. -/
def reaction (ξ C : ℝ → ℝ → ℝ) (g : ℂ → ℂ) (u : ℝ → ℝ → ℂ) (t x : ℝ) : ℂ :=
  ξ t x • g (u t x) - C t x • fderiv ℝ g (u t x) (g (u t x))

/-- The integral equation on a half-open time cylinder. -/
structure Mild (u : ℝ → ℝ → ℂ) (S : ℝ) (a : ℝ → ℂ) (f : ℝ → ℝ → ℂ) : Prop where
  continuous : ContinuousOn u.uncurry {p | p.1 ∈ Ico 0 S}
  periodic : ∀ t ∈ Ico 0 S, Function.Periodic (u t) (2 * π)
  duhamel : ∀ t ∈ Ico 0 S, ∀ x,
    u t x = heatAverage t a x + ∫ s in (0:ℝ)..t, heatAverage (t-s) (f s) x

theorem density_continuous : Continuous density := by unfold density; fun_prop

theorem norm_density_smul (z : ℝ) (v : ℂ) : ‖density z • v‖ = density z * ‖v‖ := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (density_pos _)]

theorem density_smul_integrable {f : ℝ → ℂ} (hf : Continuous f)
    {B : ℝ} (hb : ∀ z, ‖f z‖ ≤ B) :
    Integrable (fun z => density z • f z) := by
  refine (density_integrable.mul_const B).mono'
    (density_continuous.smul hf).aestronglyMeasurable (Filter.Eventually.of_forall ?_)
  intro z
  rw [norm_density_smul]
  exact mul_le_mul_of_nonneg_left (hb _) (density_pos z).le

theorem cylinder_bound {f : ℝ → ℝ → ℂ} {b : ℝ}
    (hf : ContinuousOn f.uncurry {p | p.1 ∈ Icc 0 b})
    (hp : ∀ s ∈ Icc 0 b, Function.Periodic (f s) (2 * π)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s ∈ Icc 0 b, ∀ x, ‖f s x‖ ≤ B := by
  let A := Icc 0 b ×ˢ Icc 0 (2 * π)
  have hc : IsCompact A := isCompact_Icc.prod isCompact_Icc
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn (hf.mono (fun _ hx => hx.1))
  refine ⟨max 0 B, le_max_left .., fun s hs x => ?_⟩
  obtain ⟨y,hy,he⟩ := periodic_representative (hp s hs) x
  rw [← he]
  exact (hB (s,y) ⟨hs,hy⟩).trans (le_max_right ..)

theorem heatAverage_continuous {f : ℝ → ℝ → ℂ} {b : ℝ}
    (hf : ContinuousOn f.uncurry {p | p.1 ∈ Icc 0 b})
    (hp : ∀ s ∈ Icc 0 b, Function.Periodic (f s) (2 * π)) (x : ℝ) :
    ContinuousOn (fun s => heatAverage (b-s) (f s) x) (Icc 0 b) := by
  obtain ⟨B,_,hb⟩ := cylinder_bound hf hp
  unfold heatAverage
  refine continuousOn_of_dominated ?_ ?_ (density_integrable.mul_const B)
    (Filter.Eventually.of_forall ?_)
  · intro s hs
    have hc : Continuous (fun z => (s, x + 2 * √(b-s) * z)) := by fun_prop
    exact (density_continuous.smul (hf.comp_continuous hc (fun _ => hs))).aestronglyMeasurable
  · intro s hs
    refine Filter.Eventually.of_forall fun z => ?_
    rw [norm_density_smul]
    exact mul_le_mul_of_nonneg_left (hb s hs _) (density_pos _).le
  · intro z
    have hc : Continuous (fun s => (s, x + 2 * √(b-s) * z)) := by fun_prop
    exact (show ContinuousOn (fun _ : ℝ => density z) (Icc 0 b) from continuousOn_const).smul
      (hf.comp hc.continuousOn (fun _ hs => hs))

theorem heatAverage_integrable {f : ℝ → ℂ} (hf : Continuous f)
    (hp : Function.Periodic f (2 * π)) (t x : ℝ) :
    Integrable (fun z => density z • f (x + 2 * √t * z)) := by
  obtain ⟨B,_,hb⟩ := (hp.isBounded_of_continuous two_pi_pos.ne' hf).exists_pos_norm_le
  exact density_smul_integrable (hf.comp (by fun_prop :
    Continuous (fun z => x + 2 * √t * z))) (B := B) (fun _ => hb _ ⟨_, rfl⟩)

theorem heatAverage_dist {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g)
    (hp : Function.Periodic f (2 * π)) (hq : Function.Periodic g (2 * π))
    {D : ℝ} (hd : ∀ x, ‖f x - g x‖ ≤ D) (t x : ℝ) :
    ‖heatAverage t f x - heatAverage t g x‖ ≤ D := by
  unfold heatAverage
  rw [← integral_sub (heatAverage_integrable hf hp t x) (heatAverage_integrable hg hq t x)]
  refine (norm_integral_le_of_norm_le (density_integrable.mul_const D)
    (Filter.Eventually.of_forall ?_)).trans_eq ?_
  · intro z
    rw [← smul_sub, norm_density_smul]
    exact mul_le_mul_of_nonneg_left (hd _) (density_pos _).le
  · rw [integral_mul_const, density_mass, one_mul]

end GPAM
