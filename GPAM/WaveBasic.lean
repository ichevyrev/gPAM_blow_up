module

public import GPAM.WaveDefs
public import GPAM.PowerTerminal

/-! # Smooth periodic fields with bounded time support and model tests -/

@[expose] public section
noncomputable section

open Real Set
open scoped ContDiff
namespace GPAM
open Negative

variable {u v : Negative.Field} {p B C : ℝ}

namespace BandKernel

theorem add (hu : BandKernel u) (hv : BandKernel v) : BandKernel (u + v) := by
  obtain ⟨R,hR⟩ := hu.band
  obtain ⟨S,hS⟩ := hv.band
  exact ⟨hu.smooth.add hv.smooth, fun t => (hu.periodic t).add (hv.periodic t),
    max R S, fun t h => by simp [hR t (max_lt_iff.mp h).1, hS t (max_lt_iff.mp h).2]⟩

theorem sub (hu : BandKernel u) (hv : BandKernel v) : BandKernel (u - v) := by
  obtain ⟨R,hR⟩ := hu.band
  obtain ⟨S,hS⟩ := hv.band
  exact ⟨hu.smooth.sub hv.smooth, fun t => (hu.periodic t).sub (hv.periodic t),
    max R S, fun t h => by simp [hR t (max_lt_iff.mp h).1, hS t (max_lt_iff.mp h).2]⟩

theorem mul (hu : BandKernel u) (hv : BandKernel v) : BandKernel (u * v) := by
  obtain ⟨R,hR⟩ := hu.band
  exact ⟨hu.smooth.mul hv.smooth, fun t => (hu.periodic t).mul (hv.periodic t),
    R, fun t h => by simp [hR t h]⟩

theorem const_mul (hu : BandKernel u) (a : ℝ) : BandKernel (fun t x => a * u t x) := by
  obtain ⟨R,hR⟩ := hu.band
  exact ⟨contDiff_const.mul hu.smooth, fun t x => by rw [hu.periodic t x],
    R, fun t h => by funext x; simp [hR t h]⟩

theorem heat (hu : BandKernel u) : BandKernel (scalarHeat u) := hu.dt.sub hu.dx.dx

end BandKernel

namespace Six.Osc.Small

theorem mono (h : Small u p B) (hBC : B ≤ C) : Small u p C :=
  fun φ hφ δ hδ hd s y => (h φ hφ δ hδ hd s y).trans
    (mul_le_mul_of_nonneg_right hBC (by positivity))

theorem add (hu : Continuous u.uncurry) (hv : Continuous v.uncurry)
    (h : Small u p B) (k : Small v p C) : Small (u+v) p (B+C) := by
  let G (u : Negative.Field) (_ _ : ℝ) := u
  have h₁ : CenteredBound (G u) p B := ⟨fun _ _ => hu, h⟩
  have h₂ : CenteredBound (G v) p C := ⟨fun _ _ => hv, k⟩
  exact (h₁.add h₂).bound

theorem of_bound (hp : p ≤ 0) (hB : 0 ≤ B)
    (hu : ∀ t x, |u t x| ≤ B) : Small u p (4*B) := by
  intro φ hφ δ hδ hd s y
  refine le_trans ?_ (le_mul_of_one_le_right (by positivity : 0 ≤ 4 * B)
    (one_le_rpow_of_pos_of_le_one_of_nonpos hδ hd hp))
  simpa only [testPair, smul_eq_mul, mul_comm, Real.norm_eq_abs] using
    norm_test_box (g := u) (s := s) (y := y) hφ hδ hB (fun t x _ => by
      simpa only [Real.norm_eq_abs] using hu t x)

end Six.Osc.Small
end GPAM
