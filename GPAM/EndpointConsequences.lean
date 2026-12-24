module

public import GPAM.Threshold
public import GPAM.StripConvergence
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # The test detecting the endpoint and growth of the approximating drivers -/

@[expose] public section
noncomputable section

open Set Real Filter Topology
open scoped ContDiff
namespace GPAM

/-- The order −1 estimate fails arbitrarily close to (T,0) on a fixed test. -/
def FailsEndpoint (ξ : PlaneDistribution) (T : ℝ) : Prop :=
  ∃ φ : PlaneTest, ∃ hφ : UnitTest (fun t x => φ (t,x)),
    (∀ p ∈ tsupport φ, ‖p‖ ≤ 1 / 8) ∧
    ∀ ρ : ℝ, 0 < ρ → ∀ C : ℝ, ∃ δ : ℝ, ∃ hδ : 0 < δ, ∃ s y : ℝ,
      δ ≤ 1 ∧ δ < ρ ∧ T - ρ < s - δ^2 ∧ s + δ^2 < T ∧ |y| < ρ ∧
        C * δ⁻¹ < |ξ (φ.rescaled hφ hδ s y)|

variable {ξ : PlaneDistribution} {T : ℝ}

/-- The fixed detector can be normalised in the full Cᵐ norm for any
finite m. All time derivatives and all mixed derivatives are included. -/
theorem FailsEndpoint.normalized (hf : FailsEndpoint ξ T) (m : ℕ) :
    ∃ φ : PlaneTest, ∃ hφ : UnitTest (fun t x => φ (t,x)),
      (∀ j ≤ m, ∀ p, ‖iteratedFDeriv ℝ j φ p‖ ≤ 1) ∧
      (∀ p ∈ tsupport φ, ‖p‖ ≤ 1 / 8) ∧
      ∀ ρ : ℝ, 0 < ρ → ∀ C : ℝ, ∃ δ : ℝ, ∃ hδ : 0 < δ, ∃ s y : ℝ,
        δ ≤ 1 ∧ δ < ρ ∧ T - ρ < s - δ^2 ∧ s + δ^2 < T ∧ |y| < ρ ∧
          C * δ⁻¹ < |ξ (φ.rescaled hφ hδ s y)| := by
  obtain ⟨φ,hφ,hs,hh⟩ := hf
  have hc : ContDiff ℝ ∞ φ := φ.contDiff
  obtain ⟨B,hB,hb⟩ := φ.hasCompactSupport.exists_bound_iteratedFDeriv hc m
  let a := (B+1)⁻¹
  have ha : 0 < a := by unfold a; positivity
  have ha' : a ≤ 1 := inv_le_one_of_one_le₀ (by linarith : 1 ≤ B+1)
  let ψ : PlaneTest := a • φ
  have hu : UnitTest (fun t x => ψ (t,x)) := by
    have hl (x : ℝ) (hx : |x| ≤ 1) : |a*x| ≤ 1 := by
      rw [abs_mul,abs_of_pos ha]
      exact (mul_le_of_le_one_left (abs_nonneg _) ha').trans hx
    refine ⟨ψ.continuous,fun t => ?_,fun t ht => ?_⟩
    · have h := hφ.slice t
      change UnitSlice (fun x => a * φ (t,x))
      refine ⟨contDiff_const.mul h.smooth,tsupport_mul_subset_right.trans h.support,
        fun x => hl _ (h.bound x),?_,?_⟩
      · rw [deriv_const_mul_field']
        exact fun x => hl _ (h.bound_deriv x)
      rw [deriv_const_mul_field',deriv_const_mul_field']
      exact fun x => hl _ (h.bound_deriv_deriv x)
    funext x
    change a * φ (t,x) = 0
    rw [show φ (t,x) = 0 from congrFun (hφ.time_support t ht) x,mul_zero]
  refine ⟨ψ,hu,?_,fun p hp => hs p (tsupport_smul_subset_right (fun _ => a) φ hp),?_⟩
  · intro j hj p
    change ‖iteratedFDeriv ℝ j (a • (φ : ℝ × ℝ → ℝ)) p‖ ≤ 1
    rw [iteratedFDeriv_const_smul_apply (hc.of_le (by simp) |>.contDiffAt),
      norm_smul,norm_eq_abs,abs_of_pos ha]
    rw [show a = (B+1)⁻¹ from rfl,inv_mul_le_iff₀ (by positivity)]
    linarith [hb j hj p]
  intro ρ hρ C
  obtain ⟨δ,hδ,s,y,hd,h₁,h₂,h₃,h₄,he⟩ := hh ρ hρ (C / a)
  have heq : ψ.rescaled hu hδ s y = a • φ.rescaled hφ hδ s y := by
    ext p
    change (δ^3)⁻¹ * (a * _) = a * ((δ^3)⁻¹ * _)
    ring
  refine ⟨δ,hδ,s,y,hd,h₁,h₂,h₃,h₄,?_⟩
  rw [heq,map_smul,smul_eq_mul,abs_mul,abs_of_pos ha,← div_lt_iff₀' ha]
  rwa [div_mul_eq_mul_div] at he

open Negative Six

/-- The canonical drivers eventually leave every fixed sup-norm ball.
This consequence requires only the first forcing column. -/
theorem FailsEndpoint.driver_growth {K : Field} {ζ : ℕ → Field} {κ : ℕ → ℝ}
    {d : Data} {Z : ℕ → Data} {β : ℝ}
    (hf : FailsEndpoint d.noise T) (hz : ∀ n, CanonicalLift K (ζ n) (Z n))
    (hc : StripConvergence (fun n => renorm (κ n) (Z n)) d β) (M : ℝ) :
    ∀ᶠ n in atTop, ∃ t x, M < |ζ n t x| := by
  obtain ⟨φ,hφ,_,hh⟩ := hf
  obtain ⟨δ,hδ,s,y,hd,_,_,_,_,he⟩ := hh 1 zero_lt_one (4*|M|+1)
  have hp : 0 < δ ^ degree β .driver := by positivity
  filter_upwards [hc.forcing |s| .driver _ (inv_pos.mpr hp)] with n hn
  specialize hn φ hφ δ hδ hd (s,y) le_rfl
  let ψ := φ.rescaled hφ hδ s y
  have eq : realise d (s,y) (unit .driver) = d.noise := by simp [realise,unit]
  dsimp only at hn
  rw [(hz n).columns,eq,inv_mul_cancel₀ hp.ne'] at hn
  change |inducedDistribution (ζ n) ψ - d.noise ψ| ≤ 1 at hn
  unfold ψ at hn
  rw [PlaneTest.induced_rescaled (hz n).smooth.smooth.continuous] at hn
  by_contra! h
  have hu := Osc.Small.of_bound (p := 0) le_rfl (abs_nonneg M)
    (fun t x => (h t x).trans (le_abs_self M)) _ hφ δ hδ hd s y
  rw [rpow_zero,mul_one] at hu
  have h₁ := (le_mul_of_one_le_right (by positivity : 0 ≤ 4*|M|+1)
    (one_le_inv₀ hδ |>.mpr hd)).trans_lt he
  rw [abs_sub_comm] at hn
  have hu' := abs_add_le (d.noise ψ - testPair (ζ n) (fun t x => φ (t,x)) δ s y)
    (testPair (ζ n) (fun t x => φ (t,x)) δ s y)
  rw [sub_add_cancel] at hu'
  exact h₁.not_ge (hu'.trans ((add_le_add hn hu).trans_eq (add_comm _ _)))

end GPAM
