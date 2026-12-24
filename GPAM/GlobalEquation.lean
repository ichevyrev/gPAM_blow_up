module

public import GPAM.GlobalFlow
public import GPAM.WaveLift

/-! # The global equations of both approximating families -/

@[expose] public section
noncomputable section

open Real Set Filter
open scoped ContDiff
namespace GPAM
open Negative

/-- Global existence for the reaction in equation (2), with uniqueness among
all continuous periodic mild solutions on any common time interval. -/
structure GlobalEquation (ξ C : Field) (g : ℂ → ℂ) (a : ℝ → ℂ) (u : Six.State) : Prop where
  estimates : ∃ B L, ReactionBounds (smoothReaction ξ C g) B L
  initial : u 0 = a
  mild : ∀ S, Mild u S a (reaction ξ C g u)
  unique : ∀ S v, Mild v S a (reaction ξ C g v) → ∀ t ∈ Ico 0 S, v t = u t

variable {ξ C K : Field} {g : ℂ → ℂ} {a : ℝ → ℂ} {d : Data}

theorem global_equation (hξ : BandKernel ξ) (hC : Continuous C.uncurry)
    (hp : ∀ t, Function.Periodic (C t) (2*π)) {A : ℝ} (hb : ∀ t x, |C t x| ≤ A)
    (hg : ContDiff ℝ ∞ g) (hd : ∀ j : ℕ, ∃ B, ∀ z, ‖iteratedFDeriv ℝ j g z‖ ≤ B)
    (ha : Continuous a) (hpa : Function.Periodic a (2*π)) :
    ∃ u, GlobalEquation ξ C g a u := by
  obtain ⟨B,L,h⟩ := smoothReaction_bounds hξ hC hp hb hg hd
  obtain ⟨u,h₀,hm⟩ := Flow.exists_global h ha hpa
  exact ⟨u,⟨B,L,h⟩,h₀,hm,fun S _ hv => hv.unique (hm S) hξ.smooth.continuous.continuousOn
    hC.continuousOn (fun t _ => hξ.periodic t) (fun t _ => hp t) (hg.of_le (by simp))⟩

/-- The subtracted constant acts at all times, even after the driver stops. -/
theorem Six.CanonicalLift.global_equation (h : Six.CanonicalLift K ξ d) (κ : ℝ)
    (hg : ContDiff ℝ ∞ g) (hd : ∀ j : ℕ, ∃ B, ∀ z, ‖iteratedFDeriv ℝ j g z‖ ≤ B)
    (ha : Continuous a) (hpa : Function.Periodic a (2*π)) :
    ∃ u, GlobalEquation ξ (fun _ _ => κ) g a u :=
  GPAM.global_equation h.smooth continuous_const (fun _ _ => rfl)
    (A := |κ|) (fun _ _ => le_rfl) hg hd ha hpa

variable {F f c : ℝ → ℝ} {T : ℝ}

/-- The separate truncations with variable subtraction are also global.
Only this family is asserted to stabilise exactly on every shorter window. -/
theorem ClassicalBlowup.global_truncations (h : ClassicalBlowup F f c T g) :
    ∃ v : ℕ → Six.State,
      (∀ n, GlobalEquation (truncNoise f n T) (truncCounterterm c n T) g (profile f T 0) (v n)) ∧
      ∀ S < T, ∀ᶠ n in atTop, ∀ t ∈ Icc 0 S, v n t = profile f T t := by
  have hex (n : ℕ) : ∃ u, GlobalEquation (truncNoise f n T) (truncCounterterm c n T)
      g (profile f T 0) u := by
    have hm := Six.smooth_model h.data bandKernel_zero T n
    obtain ⟨A,_,ha⟩ := hm.compact_fields.2.bounded
    exact global_equation hm.compact_fields.1 hm.subtraction.continuous
      (fun t => (hm.period t).2.1) ha h.smooth h.bounded h.smooth_initial.continuous (h.periodic 0)
  choose v hv using hex
  refine ⟨v,hv,?_⟩
  intro S hS
  obtain ⟨b,hb,hb'⟩ := exists_between hS
  filter_upwards [h.truncated_mild hb'] with n hn t ht
  exact hn.2 (v n) ((hv n).mild b) t ⟨ht.1,ht.2.trans_lt hb⟩

end GPAM
