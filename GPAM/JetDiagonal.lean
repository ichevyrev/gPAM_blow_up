module

public import GPAM.JetContinuity
public import GPAM.SixJets

/-!
# Pointwise reconstruction on a smooth window

The forcing sector has the same weighted coefficient estimates as the
solution sector. Away from the initial time, continuity of the two scalar
fields suffices to realize the forcing with a positive reconstruction
exponent. At the base point itself, the estimate determines its value.
-/

public section

open Set Real
namespace GPAM.Six
open Negative

variable {β γ η T : ℝ} {U : Jet} {ξ C Q : Field}

/-- On each closed subcylinder, the boundary weight is bounded below and
the two relevant powers of the distance both dominate the requested order. -/
private theorem remove_weight (hr : Range β γ η) {b t s d K p : ℝ} {z : ℂ}
    (hb : 0 < b) (ht : b ≤ t) (hs : b ≤ s) (hK : 0 < K) (hp : γ-β ≤ p)
    (hd : 0 ≤ d) (hd' : d ≤ min (radius t) (radius s))
    (h : min (radius t) (radius s) ^ (γ-η) * ‖z‖ ≤ K * d ^ p) :
    ‖z‖ ≤ K / radius b ^ (γ-η) * d ^ (γ-β) := by
  have h₀ : 0 < radius b := lt_min zero_lt_one (sqrt_pos_of_pos hb)
  have h₁ : radius b ≤ min (radius t) (radius s) :=
    le_min (min_le_min le_rfl (sqrt_le_sqrt ht)) (min_le_min le_rfl (sqrt_le_sqrt hs))
  have hd₁ := hd'.trans ((min_le_left ..).trans (min_le_left ..) :
    min (radius t) (radius s) ≤ 1)
  have h₂ : 0 ≤ γ-η := by linarith [hr.lower,hr.initial,hr.regularity]
  rw [div_mul_eq_mul_div, le_div_iff₀' (rpow_pos_of_pos h₀ _)]
  exact (mul_le_mul_of_nonneg_right (rpow_le_rpow h₀.le h₁ h₂) (norm_nonneg _)).trans
    (h.trans (mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_exponent_ge' hd hd₁ (sub_nonneg.mpr hr.regularity.le) hp) hK.le))

/-- Diagonal estimate up to and including the last time of the window.
The scalar fields need only be continuous between the two times. -/
theorem OnCylinder.diagonal_bound {b S R K : ℝ} (h : OnCylinder U Q β γ η S R K)
    (hr : Range β γ η) (hK : 0 < K) (hb : 0 < b)
    (hξ : ContinuousOn ξ.uncurry {p | p.1 ∈ Icc b S})
    (hC : ContinuousOn C.uncurry {p | p.1 ∈ Icc b S}) :
    ∃ A : ℝ, 0 < A ∧ ∀ t ∈ Icc b S, ∀ x ∈ Icc (-R) R, ∀ s ∈ Icc b S, ∀ y ∈ Icc (-R) R,
      parabolicDist t x s y ≤ min (radius t) (radius s) →
      ‖(ξ t x • U.u t x - C t x • U.h t x) -
        (ξ t x • U.expand Q s y t x - C t x • U.h s y)‖ ≤
      A * parabolicDist t x s y ^ (γ-β) := by
  have hk : IsCompact (Icc b S ×ˢ Icc (-R) R) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn
    ((hξ.norm.add hC.norm).mono fun _ hz => hz.1)
  have h₀ : 0 < radius b := lt_min zero_lt_one (sqrt_pos_of_pos hb)
  let L := K / radius b ^ (γ-η)
  have hL : 0 < L := div_pos hK (rpow_pos_of_pos h₀ _)
  refine ⟨max 1 B * L, mul_pos (lt_max_of_lt_left zero_lt_one) hL, ?_⟩
  intro t ht x hx s hs y hy hd
  have hz : ‖ξ t x‖ + ‖C t x‖ ≤ max 1 B :=
    (le_abs_self _).trans ((hB (t,x) ⟨ht,hx⟩).trans (le_max_right ..))
  have hi := h.increments t ⟨hb.trans_le ht.1,ht.2⟩ x hx s ⟨hb.trans_le hs.1,hs.2⟩ y hy hd
  have hd₀ := parabolicDist_nonneg t x s y
  have hu := remove_weight hr hb ht.1 hs.1 hK (by linarith [hr.lower]) hd₀ hd hi.1
  have hh := remove_weight hr hb ht.1 hs.1 hK (by linarith [hr.lower]) hd₀ hd hi.2.1
  rw [sub_sub_sub_comm, ← smul_sub, ← smul_sub, mul_assoc]
  refine (norm_sub_le ..).trans ?_
  rw [norm_smul, norm_smul]
  refine (add_le_add (mul_le_mul_of_nonneg_left hu (norm_nonneg _))
    (mul_le_mul_of_nonneg_left hh (norm_nonneg _))).trans ?_
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right hz (mul_nonneg hL.le (rpow_nonneg hd₀ _))

theorem Modelled.diagonal_bound (hU : Modelled U Q β γ η T) (hr : Range β γ η)
    (hξ : ContinuousOn ξ.uncurry {p | p.1 < T}) (hC : ContinuousOn C.uncurry {p | p.1 < T})
    {b S : ℝ} (hb : 0 < b) (_hbS : b ≤ S) (hS : S < T) (R : ℝ) :
    ∃ A : ℝ, 0 < A ∧ ∀ t ∈ Icc b S, ∀ x ∈ Icc (-R) R, ∀ s ∈ Icc b S, ∀ y ∈ Icc (-R) R,
      parabolicDist t x s y ≤ min (radius t) (radius s) →
      ‖(ξ t x • U.u t x - C t x • U.h t x) -
        (ξ t x • U.expand Q s y t x - C t x • U.h s y)‖ ≤
      A * parabolicDist t x s y ^ (γ-β) := by
  obtain ⟨K,hK,h⟩ := hU S hS R
  have hi : {p : Point | p.1 ∈ Icc b S} ⊆ {p | p.1 < T} := fun _ hz => hz.2.trans_lt hS
  exact h.diagonal_bound hr hK hb (hξ.mono hi) (hC.mono hi)

/-- The diagonal is forced already by testing the pointwise estimate at
the base point, since its reconstruction order is strictly positive. -/
theorem diagonal_unique (hr : Range β γ η) {A s y : ℝ} {z : ℂ}
    (h : ‖z - (ξ s y • U.expand Q s y s y - C s y • U.h s y)‖ ≤
      A * parabolicDist s y s y ^ (γ-β)) :
    z = ξ s y • U.u s y - C s y • U.h s y := by
  simpa [Jet.expand, parabolicDist, zero_rpow (sub_pos.mpr hr.regularity).ne',
    sub_eq_zero] using h

end GPAM.Six
