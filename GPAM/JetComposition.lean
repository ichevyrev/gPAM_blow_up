module

public import GPAM.SixJets
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Composition in the weighted six-symbol space

On each subcylinder, the leading coefficient ranges over a bounded set.
A single local Lipschitz bound for the derivative controls both the Taylor
remainder in the constant coefficient and the increments of the other
coefficients. The weight estimate uses only the Hölder bound on the model.
-/

public section
noncomputable section

open Set Real Metric
open scoped ContDiff
namespace GPAM.Six
open Negative

variable {β γ η T B C K L d r : ℝ} {U : Jet} {Q : Field} {g : ℂ → ℂ}

/-- For increments at distance d up to boundary scale r, a decrease in the
power of d can pay for an equal decrease in the power of r. -/
private theorem lower_order {a b p q A : ℝ} (hd : 0 ≤ d) (hdr : d ≤ r)
    (hr : 0 < r) (hr' : r ≤ 1) (hA : 0 ≤ A) (hK : 0 ≤ K) (hp : 0 ≤ p)
    (hpa : p ≤ a) (hbalance : q ≤ b + (a-p)) (h : r ^ q * A ≤ K * d ^ a) :
    r ^ b * A ≤ K * d ^ p := by
  apply le_of_mul_le_mul_left _ (rpow_pos_of_pos hr (a-p))
  have hap := sub_nonneg.mpr hpa
  calc
    r ^ (a-p) * (r ^ b * A) = r ^ (b+(a-p)) * A := by rw [rpow_add hr]; ring
    _ ≤ r ^ q * A := mul_le_mul_of_nonneg_right
      (rpow_le_rpow_of_exponent_ge hr hr' hbalance) hA
    _ ≤ K * d ^ a := h
    _ = d ^ (a-p) * (K * d ^ p) := by
      conv_lhs => rw [← sub_add_cancel a p, rpow_add_of_nonneg hd hap hp]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (rpow_le_rpow hd hdr hap) (by positivity)

private theorem shrink_weight {b s : ℝ} {z : ℂ} (hr : 0 < r) (hrs : r ≤ s)
    (hb : 0 ≤ b) (h : s ^ b * ‖z‖ ≤ C) : r ^ b * ‖z‖ ≤ C :=
  (mul_le_mul_of_nonneg_right (rpow_le_rpow hr.le hrs hb) (norm_nonneg _)).trans h

/-- Scalar consequences of smoothness on the range of u. -/
private structure LocalBounds (g : ℂ → ℂ) (C L : ℝ) : Prop where
  pos : 0 < L
  value : ∀ u, ‖u‖ ≤ C → ‖g u‖ ≤ L
  deriv : ∀ u, ‖u‖ ≤ C → ‖fderiv ℝ g u‖ ≤ L
  lip : ∀ u, ‖u‖ ≤ C → ∀ v, ‖v‖ ≤ C →
    ‖fderiv ℝ g u - fderiv ℝ g v‖ ≤ L * ‖u-v‖
  taylor : ∀ u, ‖u‖ ≤ C → ∀ v, ‖v‖ ≤ C →
    ‖g u - g v - fderiv ℝ g v (u-v)‖ ≤ L * ‖u-v‖ * ‖u-v‖

private theorem local_bounds (hg : ContDiff ℝ ∞ g) (C : ℝ) : ∃ L, LocalBounds g C L := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ g) := hg.fderiv_right (by simp)
  have hc := isCompact_closedBall (0 : ℂ) C
  have hv := convex_closedBall (0 : ℂ) C
  obtain ⟨A,hA⟩ := hc.exists_bound_of_continuousOn hg.continuous.continuousOn
  obtain ⟨D,hD⟩ := hc.exists_bound_of_continuousOn hd.continuous.continuousOn
  obtain ⟨M,hM⟩ := hd.contDiffOn.exists_lipschitzOnWith (by simp) hv hc
  let L : ℝ := max (max 1 A) (max D M)
  have hL : 0 < L := lt_max_of_lt_left (lt_max_of_lt_left zero_lt_one)
  have hmem (u : ℂ) : ‖u‖ ≤ C ↔ u ∈ closedBall (0 : ℂ) C := by simp
  have hlip (u : ℂ) (hu : ‖u‖ ≤ C) (v : ℂ) (hv : ‖v‖ ≤ C) :
      ‖fderiv ℝ g u - fderiv ℝ g v‖ ≤ L * ‖u-v‖ := by
    have hh := hM.dist_le_mul u ((hmem u).mp hu) v ((hmem v).mp hv)
    rw [dist_eq_norm, dist_eq_norm] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right
      ((le_max_right ..).trans (le_max_right ..)) (norm_nonneg _))
  refine ⟨L,hL, fun u hu => (hA u ((hmem u).mp hu)).trans
    ((le_max_right ..).trans (le_max_left ..)), fun u hu => (hD u ((hmem u).mp hu)).trans
    ((le_max_left ..).trans (le_max_right ..)), hlip, ?_⟩
  intro u hu v hw
  refine (convex_segment v u).norm_image_sub_le_of_norm_fderiv_le'
    (fun z _ => hg.differentiable (by simp) z) ?_ (left_mem_segment ..) (right_mem_segment ..)
  intro z hz
  have hm := hv.segment_subset ((hmem v).mp hw) ((hmem u).mp hu) hz
  exact (hlip z ((hmem z).mpr hm) v hw).trans
    (mul_le_mul_of_nonneg_left (norm_sub_le_of_mem_segment hz) hL.le)

private theorem state_increment (hr : Range β γ η) (hC : 0 < C) {t x s y : ℝ}
    (hQ : |Q t x - Q s y| ≤ B * parabolicDist t x s y ^ (2-β)) (hr₀ : 0 < r) (hr₁ : r ≤ 1)
    (hd : parabolicDist t x s y ≤ r)
    (hu : r ^ (γ-η) * ‖U.u t x - U.expand Q s y t x‖ ≤ C * parabolicDist t x s y ^ γ)
    (hh : r ^ (2-β-η) * ‖U.h s y‖ ≤ C) (ha : r ^ (1-η) * ‖U.a s y‖ ≤ C) :
    r ^ (2-β-η) * ‖U.u t x - U.u s y‖ ≤ (C+B*C+C) * parabolicDist t x s y ^ (2-β) := by
  let d := parabolicDist t x s y
  have hd₀ := parabolicDist_nonneg t x s y
  have hα : 0 ≤ 2-β := by linarith [hr.upper]
  have hu' := lower_order (b := 2-β-η) hd₀ hd hr₀ hr₁ (norm_nonneg _) hC.le hα
    (by linarith [hr.lower,hr.regularity]) (by linarith) hu
  have hs : r ^ (1-η) * ‖(x-y) • U.a s y‖ ≤ C * d ^ (1:ℝ) := by
    rw [rpow_one, norm_smul, Real.norm_eq_abs, mul_left_comm, mul_comm C]
    exact mul_le_mul (le_add_of_nonneg_left (sqrt_nonneg _)) ha (by positivity) hd₀
  have hs' := lower_order (b := 2-β-η) hd₀ hd hr₀ hr₁ (norm_nonneg _) hC.le hα
    (by linarith [hr.lower]) (by linarith) hs
  have hq : r ^ (2-β-η) * ‖(Q t x - Q s y) • U.h s y‖ ≤ B*C*d ^ (2-β) := by
    rw [norm_smul, Real.norm_eq_abs, mul_left_comm, mul_right_comm B C]
    exact mul_le_mul hQ hh (by positivity)
      ((abs_nonneg _).trans hQ)
  rw [show U.u t x - U.u s y = (U.u t x - U.expand Q s y t x) +
    (Q t x - Q s y) • U.h s y + (x-y) • U.a s y by unfold Jet.expand; abel]
  refine (mul_le_mul_of_nonneg_left ((norm_add_le ..).trans
    (add_le_add_left (norm_add_le ..) _)) (rpow_pos_of_pos hr₀ _).le).trans ?_
  rw [mul_add, mul_add, add_mul, add_mul]
  exact add_le_add (add_le_add hu' hq) hs'

private theorem linear_bound (hl : LocalBounds g C L) {u z : ℂ} {p A : ℝ} (hu : ‖u‖ ≤ C)
    (hr₀ : 0 < r) (hz : r ^ p * ‖z‖ ≤ A) : r ^ p * ‖fderiv ℝ g u z‖ ≤ L * A := by
  refine (mul_le_mul_of_nonneg_left ((fderiv ℝ g u).le_of_opNorm_le (hl.deriv u hu) z)
    (rpow_pos_of_pos hr₀ _).le).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hz hl.pos.le

private theorem product_bound {a b : ℝ} {w z : ℂ} (hr : 0 < r) (hK : 0 ≤ K) (hd : 0 ≤ d)
    (hw : r ^ a * ‖w‖ ≤ K * d ^ (2-β))
    (hz : r ^ b * ‖z‖ ≤ C) :
    r ^ (a+b) * (‖w‖ * ‖z‖) ≤ K * C * d ^ (2-β) := by
  rw [rpow_add hr, mul_mul_mul_comm, mul_right_comm K C]
  exact mul_le_mul hw hz (by positivity) (by positivity)

/-- The derivative increments are the same calculation at degree α and
degree one. The degree b only affects the available power of r. -/
private theorem derivative_increment (hr : Range β γ η) (hl : LocalBounds g C L)
    {u v w z : ℂ} {b : ℝ} (hu : ‖u‖ ≤ C) (hv : ‖v‖ ≤ C)
    (hb : 2-β ≤ b) (hb' : b ≤ 1) (hC : 0 < C) (hK : 0 < K)
    (hr₀ : 0 < r) (hr₁ : r ≤ 1) (hd : 0 ≤ d) (hdr : d ≤ r)
    (hδ : r ^ (2-β-η) * ‖u-v‖ ≤ K * d ^ (2-β))
    (hz : r ^ (b-η) * ‖z‖ ≤ C)
    (hw : r ^ (γ-η) * ‖w-z‖ ≤ C * d ^ (γ-b)) :
    r ^ (γ-η) * ‖fderiv ℝ g u w - fderiv ℝ g v z‖ ≤
      (L*C + L*(K*C)) * d ^ (γ-b) := by
  have hp := product_bound hr₀ hK.le hd hδ hz
  have hp' := lower_order (b := γ-η) (p := γ-b) hd hdr hr₀ hr₁ (by positivity)
    (by positivity) (by linarith [hr.lower,hr.regularity])
    (by linarith [hr.cutoff]) (by linarith [hr.weight]) hp
  have hD : r ^ (γ-η) * ‖(fderiv ℝ g u - fderiv ℝ g v) z‖ ≤ L * (K*C * d ^ (γ-b)) := by
    refine (mul_le_mul_of_nonneg_left
      ((fderiv ℝ g u - fderiv ℝ g v).le_of_opNorm_le (hl.lip u hu v hv) z)
      (rpow_pos_of_pos hr₀ _).le).trans ?_
    rw [mul_assoc L, mul_left_comm]
    exact mul_le_mul_of_nonneg_left hp' hl.pos.le
  rw [show fderiv ℝ g u w - fderiv ℝ g v z =
    fderiv ℝ g u (w-z) + (fderiv ℝ g u - fderiv ℝ g v) z by
      rw [map_sub, sub_apply]; abel]
  refine (mul_le_mul_of_nonneg_left (norm_add_le ..) (rpow_pos_of_pos hr₀ _).le).trans ?_
  rw [mul_add, add_mul, mul_assoc L C, mul_assoc L (K*C)]
  exact add_le_add (linear_bound hl hu hr₀ hw) hD

/-- Subtracting the re-expansion leaves a quadratic Taylor error and
the original modelled remainder acted on by Dg. -/
private theorem value_increment (hr : Range β γ η) (hl : LocalBounds g C L)
    {t x s y : ℝ} (hu : ‖U.u t x‖ ≤ C) (hv : ‖U.u s y‖ ≤ C)
    (hK : 0 < K) (hr₀ : 0 < r) (hr₁ : r ≤ 1) (hd : 0 ≤ d) (hdr : d ≤ r)
    (hδ : r ^ (2-β-η) * ‖U.u t x - U.u s y‖ ≤ K * d ^ (2-β))
    (he : r ^ (γ-η) * ‖U.u t x - U.expand Q s y t x‖ ≤ C * d ^ γ) :
    r ^ (γ-η) * ‖(force g U).u t x - (force g U).expand Q s y t x‖ ≤
      (L*(K*K) + L*C) * d ^ γ := by
  let u := U.u t x
  let v := U.u s y
  have hp : r ^ ((2-β-η)+(2-β-η)) * (‖u-v‖ * ‖u-v‖) ≤ K*K * d ^ ((2-β)+(2-β)) := by
    have hα : 0 ≤ 2-β := by linarith [hr.upper]
    rw [rpow_add hr₀, rpow_add_of_nonneg hd hα hα, mul_mul_mul_comm, mul_mul_mul_comm K K]
    exact mul_le_mul hδ hδ (by positivity) (by positivity)
  have hp' := lower_order (b := γ-η) (p := γ) hd hdr hr₀ hr₁ (by positivity)
    (by positivity) (by linarith [hr.lower,hr.regularity])
    (by linarith [hr.cutoff]) (by linarith [hr.weight]) hp
  have hD : r ^ (γ-η) * ‖g u - g v - fderiv ℝ g v (u-v)‖ ≤ L * (K*K * d ^ γ) := by
    refine (mul_le_mul_of_nonneg_left (hl.taylor u hu v hv) (rpow_pos_of_pos hr₀ _).le).trans ?_
    rw [mul_assoc L, mul_left_comm]
    exact mul_le_mul_of_nonneg_left hp' hl.pos.le
  rw [show (force g U).u t x - (force g U).expand Q s y t x =
    (g u - g v - fderiv ℝ g v (u-v)) +
    fderiv ℝ g v (U.u t x - U.expand Q s y t x) by
      simp only [force, Jet.expand, u, v, map_sub, map_add, map_smul]
      abel]
  refine (mul_le_mul_of_nonneg_left (norm_add_le ..) (rpow_pos_of_pos hr₀ _).le).trans ?_
  rw [mul_add, add_mul, mul_assoc L (K*K), mul_assoc L C]
  exact add_le_add hD (linear_bound hl hv hr₀ he)

/-- The weighted bounds including the terminal time. -/
@[expose] def ClosedModelled (U : Jet) (Q : Field) (β γ η S : ℝ) : Prop :=
  ∀ R : ℝ, ∃ C : ℝ, 0 < C ∧ OnCylinder U Q β γ η S R C

/-- Composition only needs the increment estimate on each rectangle
of the given window. All constants may depend on the rectangle. -/
theorem ClosedModelled.forcing (h : ClosedModelled U Q β γ η T) (hr : Range β γ η)
    (hQ : ∀ R : ℝ, ∃ B : ℝ, 0 ≤ B ∧
      ∀ t ∈ Ioc 0 T, ∀ x ∈ Icc (-R) R, ∀ s ∈ Ioc 0 T, ∀ y ∈ Icc (-R) R,
        parabolicDist t x s y ≤ 1 →
          |Q t x - Q s y| ≤ B * parabolicDist t x s y ^ (2-β))
    (hg : ContDiff ℝ ∞ g) : ClosedModelled (force g U) Q β γ η T := by
  intro R
  obtain ⟨C,hC,hU⟩ := h R
  obtain ⟨B,hB,hinc⟩ := hQ R
  obtain ⟨L,hl⟩ := local_bounds hg C
  have hL := hl.pos
  let K := C+B*C+C
  have hK : 0 < K := by unfold K; positivity
  let M := L + L*C + L*(K*K) + L*(K*C)
  have hM : 0 < M := by unfold M; positivity
  have h₁ : L ≤ M := by
    unfold M
    linarith [mul_pos hL hC, mul_pos hL (mul_pos hK hK), mul_pos hL (mul_pos hK hC)]
  have h₂ : L*C ≤ M := by
    unfold M
    linarith [mul_pos hL (mul_pos hK hK), mul_pos hL (mul_pos hK hC)]
  have h₃ : L*(K*K) + L*C ≤ M := by unfold M; linarith [mul_pos hL (mul_pos hK hC)]
  have h₄ : L*C + L*(K*C) ≤ M := by unfold M; linarith [mul_pos hL (mul_pos hK hK)]
  refine ⟨M,hM,?_,?_⟩
  · intro t ht x hx
    obtain ⟨hu,hh,ha⟩ := hU.size t ht x hx
    have hr₀ : 0 < radius t := lt_min zero_lt_one (sqrt_pos_of_pos ht.1)
    exact ⟨(hl.value _ hu).trans h₁, (linear_bound hl hu hr₀ hh).trans h₂,
      (linear_bound hl hu hr₀ ha).trans h₂⟩
  intro t ht x hx s hs y hy d r hd
  have hu := (hU.size t ht x hx).1
  obtain ⟨hv,hh,ha⟩ := hU.size s hs y hy
  have hr₀ : 0 < r := lt_min (lt_min zero_lt_one (sqrt_pos_of_pos ht.1))
    (lt_min zero_lt_one (sqrt_pos_of_pos hs.1))
  have hr₁ : r ≤ 1 := (min_le_left ..).trans (min_le_left ..)
  have hd₀ := parabolicDist_nonneg t x s y
  have hh' := shrink_weight hr₀ (min_le_right ..) (sub_nonneg.mpr hr.initial.le) hh
  have ha' := shrink_weight hr₀ (min_le_right ..) (by linarith [hr.lower,hr.initial]) ha
  obtain ⟨he,hδh,hδa⟩ := hU.increments t ht x hx s hs y hy hd
  have hδ := state_increment hr hC (hinc t ht x hx s hs y hy (hd.trans hr₁)) hr₀ hr₁ hd he hh' ha'
  have hα : 2-β ≤ 1 := by linarith [hr.lower]
  refine ⟨(value_increment hr hl hu hv hK hr₀ hr₁ hd₀ hd hδ he).trans ?_,
    (derivative_increment hr hl hu hv le_rfl hα hC hK hr₀ hr₁ hd₀ hd hδ hh' hδh).trans ?_,
    (derivative_increment hr hl hu hv hα le_rfl hC hK hr₀ hr₁ hd₀ hd hδ ha' hδa).trans ?_⟩
  · exact mul_le_mul_of_nonneg_right h₃ (rpow_nonneg hd₀ _)
  · exact mul_le_mul_of_nonneg_right h₄ (rpow_nonneg hd₀ _)
  · exact mul_le_mul_of_nonneg_right h₄ (rpow_nonneg hd₀ _)

end GPAM.Six
