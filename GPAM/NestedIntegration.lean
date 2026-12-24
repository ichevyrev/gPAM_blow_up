module

public import GPAM.NestedColumn

/-! # Integration of the centred product and reconstruction of its nested forcing -/

@[expose] public section
noncomputable section

open Real Set MeasureTheory
open scoped ContDiff
namespace GPAM.Six
open Negative Osc

variable {K u v ξ C : Field} {p β : ℝ}

theorem smoothPotential_add (hK : Remainder K) (hu : BandKernel u) (hv : BandKernel v) :
    smoothPotential K (u+v) = smoothPotential K u + smoothPotential K v := by
  have he : conv K (u+v) = conv K u + conv K v := by
    obtain ⟨B,hb⟩ := hu.band
    obtain ⟨D,hd⟩ := hv.band
    have hs (t : ℝ) (ht : max B D < |t|) : (u+v) t = 0 := by
      simp [hb t (max_lt_iff.mp ht).1, hd t (max_lt_iff.mp ht).2]
    funext t
    obtain ⟨L,hL,_,hl⟩ := hK.cut (t+max B D)
    have h₁ := conv_sameBelow hb
      (fun s h => hl s (h.trans (add_le_add_right (le_max_left B D) t))) t le_rfl
    have h₂ := conv_sameBelow hd
      (fun s h => hl s (h.trans (add_le_add_right (le_max_right B D) t))) t le_rfl
    rw [Pi.add_apply,← conv_sameBelow hs hl t le_rfl,← h₁,← h₂,conv_add hL hu hv,Pi.add_apply]
  rw [smoothPotential,he,gaussian_add hu hv,smoothPotential,smoothPotential]
  abel

theorem smoothPotential_mul (K u : Field) (a : ℝ) :
    smoothPotential K (fun t x => a * u t x) = fun t x => a * smoothPotential K u t x := by
  funext t x
  simp only [smoothPotential,gaussianPotential,conv,Pi.sub_apply,mul_sub]
  congr 1
  · simp_rw [mul_assoc a, integral_const_mul]
  simp_rw [mul_left_comm _ a,integral_const_mul]

namespace Nested

/-- K acting on Π_z((IΞ)Ξ) before the Taylor subtraction. -/
theorem convolve_product (hK : Remainder K) (hξ : BandKernel ξ) (hC : BandKernel C) (z : Point) :
    let Q := smoothPotential K ξ
    let P := smoothPotential K (Q * ξ - C)
    smoothPotential K (columnValue ξ C Q z .product) = fun t x => P t x - Q z.1 z.2 * Q t x := by
  let Q := smoothPotential K ξ
  have he : columnValue ξ C Q z .product =
      Q * ξ - C + (fun t x => -Q z.1 z.2 * ξ t x) := by
    funext t x
    simp only [columnValue,Pi.add_apply,Pi.sub_apply,Pi.mul_apply]
    ring
  dsimp only
  rw [he,smoothPotential_add hK (nested_source hξ hC hK) (hξ.const_mul _),smoothPotential_mul]
  funext t x
  simp only [Pi.add_apply,neg_mul,Q,sub_eq_add_neg]

/-- For 1 < β < 2 the realised symbol I((IΞ)Ξ) is the
convolution minus exactly the monomials of degree strictly below 4−2β. -/
theorem integration (hK : Remainder K) (hξ : BandKernel ξ) (hC : BandKernel C)
    (β : ℝ) (z w : Point) :
    let Q := smoothPotential K ξ
    let P := smoothPotential K (Q * ξ - C)
    let I := smoothPotential K (columnValue ξ C Q z .product)
    primitive β Q P z w = I w.1 w.2 - I z.1 z.2 -
      (if 1 < 4-2*β then deriv (I z.1) z.2 else 0) * (w.2-z.2) := by
  let Q := smoothPotential K ξ
  let P := smoothPotential K (Q * ξ - C)
  have hc : ContDiff ℝ ∞ Q.uncurry := (gaussian_lift hK hξ).potential
  have hp : ContDiff ℝ ∞ P.uncurry := (gaussian_lift hK (nested_source hξ hC hK)).potential
  have hx : ContDiff ℝ ∞ (Q z.1) := hc.comp (contDiff_const.prodMk contDiff_id)
  have hy : ContDiff ℝ ∞ (P z.1) := hp.comp (contDiff_const.prodMk contDiff_id)
  have he := ((hy.differentiable (by simp) z.2).hasDerivAt.sub
    ((hx.differentiable (by simp) z.2).hasDerivAt.const_mul (Q z.1 z.2))).deriv
  dsimp only
  rw [convolve_product hK hξ hC z]
  change primitive β Q P z w = _ - _ -
    (if 1 < 4-2*β then deriv (P z.1 - fun x => Q z.1 z.2 * Q z.1 x) z.2 else 0) * _
  rw [he,primitive,linear,slope]
  dsimp only [P,Q]
  ring

theorem reconstruct_nested (p : ℝ) (Q P ξ C : Field) (z w : Point) :
    column p Q P ξ C z w =
      primitive p Q P z w * columnValue ξ C Q w .driver w.1 w.2 +
      (Q w.1 w.2 - Q z.1 z.2) * columnValue ξ C Q w .product w.1 w.2 +
      (linear p Q P w - linear p Q P z) * columnValue ξ C Q w .space w.1 w.2 := by
  simpa only [diagonal,sub_zero] using reexpand p Q P ξ C z w w

end Nested
end GPAM.Six
