module

public import GPAM.SixJets
public import GPAM.ParabolicTaylor
import Mathlib.Tactic.Module

/-!
# Lifting smooth functions in the six-symbol model

The Taylor cancellation is the same in both sectors. The chain rule
preserves the slope identity, hence one estimate gives both weighted
modelled distributions, including the approach to the initial time.
-/

public section
noncomputable section

open Set Real
open scoped ContDiff
namespace GPAM.Six
open Negative

variable {β γ η T : ℝ} {Q : Field} {U : Jet} {g : ℂ → ℂ} {u : State}

structure SmoothJet (U : Jet) (Q : Field) (T : ℝ) : Prop where
  value : ContDiffOn ℝ ∞ U.u.uncurry {p | p.1 < T}
  noise : ContDiffOn ℝ ∞ U.h.uncurry {p | p.1 < T}
  space : ContDiffOn ℝ ∞ U.a.uncurry {p | p.1 < T}
  slope : ∀ s < T, ∀ y, U.a s y = deriv (U.u s) y - deriv (Q s) y • U.h s y

theorem smooth_lift (hu : ContDiffOn ℝ ∞ u.uncurry {p | p.1 < T})
    (hQ : ContDiffOn ℝ ∞ Q.uncurry {p | p.1 < T}) (hg : ContDiff ℝ ∞ g) :
    SmoothJet (lift Q g u) Q T :=
  ⟨hu, hg.comp_contDiffOn hu, (smooth_parabolic_space hu).sub
    ((smooth_parabolic_space hQ).smul (hg.comp_contDiffOn hu)), fun _ _ _ => rfl⟩

theorem SmoothJet.forcing (h : SmoothJet U Q T) (hg : ContDiff ℝ ∞ g) :
    SmoothJet (force g U) Q T := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ g) := hg.fderiv_right (by simp)
  have hc := hd.comp_contDiffOn h.value
  refine ⟨hg.comp_contDiffOn h.value, hc.clm_apply h.noise, hc.clm_apply h.space, ?_⟩
  intro s hs y
  have hu : ContDiff ℝ ∞ (U.u s) := h.value.comp_contDiff
    (contDiff_const.prodMk contDiff_id) (fun _ => hs)
  have he := ((hg.differentiable (by simp) (U.u s y)).hasFDerivAt.comp_hasDerivAt y
    (hu.differentiable (by simp) y).hasDerivAt).deriv
  change fderiv ℝ g (U.u s y) (U.a s y) =
    deriv (g ∘ U.u s) y - deriv (Q s) y • fderiv ℝ g (U.u s y) (U.h s y)
  rw [h.slope s hs, map_sub, map_smul, he]

private theorem weighted_le {r p : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (hp : 0 ≤ p)
    (z : ℂ) : r ^ p * ‖z‖ ≤ ‖z‖ :=
  mul_le_of_le_one_left (norm_nonneg _) (rpow_le_one hr hr' hp)

private theorem lower_power {d q p A B : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 1)
    (hp : 0 ≤ p) (hpq : p ≤ q) (ha : 0 ≤ A) (hab : A ≤ B) :
    A * d ^ q ≤ B * d ^ p :=
  (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_ge' hd hd' hp hpq) ha).trans
    (mul_le_mul_of_nonneg_right hab (rpow_nonneg hd _))

/-- The order-two cancellation on a closed window uses only smoothness
of the fields on the window itself and the slope identity. -/
theorem closed_modelled_of_slope {S : ℝ} (hr : Range β γ η)
    (hu : ContDiffOn ℝ ∞ U.u.uncurry {p | p.1 ∈ Icc 0 S})
    (hh : ContDiffOn ℝ ∞ U.h.uncurry {p | p.1 ∈ Icc 0 S})
    (ha : ContDiffOn ℝ ∞ U.a.uncurry {p | p.1 ∈ Icc 0 S})
    (hQ : ContDiffOn ℝ ∞ Q.uncurry {p | p.1 ∈ Icc 0 S})
    (hux : ContDiffOn ℝ ∞ (fun p : Point => deriv (U.u p.1) p.2) {p | p.1 ∈ Icc 0 S})
    (hQx : ContDiffOn ℝ ∞ (fun p : Point => deriv (Q p.1) p.2) {p | p.1 ∈ Icc 0 S})
    (hslope : ∀ s ∈ Ioc 0 S, ∀ y, U.a s y = deriv (U.u s) y - deriv (Q s) y • U.h s y) :
    ∀ R : ℝ, ∃ C : ℝ, 0 < C ∧ OnCylinder U Q β γ η S R C := by
  intro R
  obtain ⟨A,hA,h₁⟩ := closed_parabolic_bound (R := R) hu
  obtain ⟨B,hB,h₂⟩ := closed_parabolic_bound (R := R) hh
  obtain ⟨C,hC,h₃⟩ := closed_parabolic_bound (R := R) ha
  obtain ⟨D,hD,h₄⟩ := closed_parabolic_lip (R := R) hh
  obtain ⟨E,hE,h₅⟩ := closed_parabolic_lip (R := R) ha
  obtain ⟨F,hF,h₆⟩ := closed_parabolic_taylor (R := R) hu hux
  obtain ⟨G,hG,h₇⟩ := closed_parabolic_taylor (R := R) hQ hQx
  let M := A+B+C+D+E+(F+G*B)
  have hGB := mul_pos hG hB
  have hb := hr.lower
  have hg := hr.regularity
  have hc := hr.cutoff
  have hi := hr.initial
  refine ⟨M, by unfold M; positivity, ?_, ?_⟩
  · intro t ht x hx
    have ht' := Ioc_subset_Icc_self ht
    have h₀ : 0 ≤ radius t := le_min zero_le_one (sqrt_nonneg _)
    have h₁' : radius t ≤ 1 := min_le_left ..
    exact ⟨(h₁ t ht' x hx).trans (by unfold M; linarith),
      (weighted_le h₀ h₁' (by linarith : 0 ≤ 2-β-η) _).trans
        ((h₂ t ht' x hx).trans (by unfold M; linarith)),
      (weighted_le h₀ h₁' (by linarith : 0 ≤ 1-η) _).trans
        ((h₃ t ht' x hx).trans (by unfold M; linarith))⟩
  intro t ht x hx s hs y hy d r hd
  have ht' := Ioc_subset_Icc_self ht
  have hs' := Ioc_subset_Icc_self hs
  have hr₀ : 0 ≤ r := by unfold r radius; positivity
  have hr₁ : r ≤ 1 := (min_le_left ..).trans (min_le_left ..)
  have hd₀ : 0 ≤ d := parabolicDist_nonneg ..
  have hd₁ := hd.trans hr₁
  have hw := weighted_le hr₀ hr₁ (by linarith : 0 ≤ γ-η)
  refine ⟨(hw _).trans ?_, (hw _).trans ((h₄ t ht' x hx s hs' y hy hd₁).trans ?_),
    (hw _).trans ((h₅ t ht' x hx s hs' y hy hd₁).trans ?_)⟩
  · rw [show U.u t x - U.expand Q s y t x =
        (U.u t x - U.u s y - (x-y) • deriv (U.u s) y) -
        (Q t x - Q s y - (x-y) * deriv (Q s) y) • U.h s y by
          rw [Jet.expand, hslope s hs]
          module]
    have hq := h₇ t ht' x hx s hs' y hy hd₁
    rw [smul_eq_mul] at hq
    refine (norm_sub_le ..).trans ?_
    rw [norm_smul]
    refine (add_le_add (h₆ t ht' x hx s hs' y hy hd₁)
      (mul_le_mul hq (h₂ s hs' y hy) (norm_nonneg _) (by positivity))).trans ?_
    change F * d ^ 2 + G * d ^ 2 * B ≤ M * d ^ γ
    rw [show F * d ^ 2 + G * d ^ 2 * B = (F + G * B) * d ^ (2:ℝ) by rw [rpow_two]; ring]
    exact lower_power hd₀ hd₁ (by linarith) (by linarith) (by positivity) (by unfold M; linarith)
  · simpa only [rpow_one] using lower_power hd₀ hd₁ (by linarith : 0 ≤ γ-(2-β))
      (by linarith : γ-(2-β) ≤ 1) hD.le (show D ≤ M by unfold M; linarith)
  · simpa only [rpow_one] using lower_power hd₀ hd₁ (by linarith : 0 ≤ γ-1)
      (by linarith : γ-1 ≤ 1) hE.le (show E ≤ M by unfold M; linarith)

theorem SmoothJet.modelled (h : SmoothJet U Q T)
    (hQ : ContDiffOn ℝ ∞ Q.uncurry {p | p.1 < T}) (hr : Range β γ η) :
    Modelled U Q β γ η T := by
  intro S hS
  have hi : {p : Point | p.1 ∈ Icc 0 S} ⊆ {p | p.1 < T} := fun _ hz => hz.2.trans_lt hS
  exact closed_modelled_of_slope hr (h.value.mono hi) (h.noise.mono hi)
    (h.space.mono hi) (hQ.mono hi) ((smooth_parabolic_space h.value).mono hi)
    ((smooth_parabolic_space hQ).mono hi) (fun s hs => h.slope s (hs.2.trans_lt hS))

end GPAM.Six
