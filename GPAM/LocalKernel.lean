module

public import GPAM.CanonicalModel
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! # Agreement on earlier half-spaces for a single fixed global kernel -/

@[expose] public section
noncomputable section

open Real Set
open scoped ContDiff
namespace GPAM.Six
open Negative

/-- Agreement of the raw forcing distributions globally, with agreement
of the integrated field through observation time S. -/
structure SameBelow (S : ℝ) (d e : Data) : Prop where
  noise : d.noise = e.noise
  spatial : d.spatial = e.spatial
  product : d.product = e.product
  potential : ∀ t ≤ S, d.Q t = e.Q t

/-- Smooth causal periodic heat remainder, without any restriction on
its large positive time behaviour. -/
structure Remainder (K : Field) : Prop where
  smooth : ContDiff ℝ ∞ K.uncurry
  periodic : ∀ t, Function.Periodic (K t) (2*π)
  causal : ∀ t < 0, K t = 0

variable {K L : Field} {S T : ℝ}

theorem Remainder.cut (h : Remainder K) (S : ℝ) :
    ∃ L, BandKernel L ∧ (∀ t < 0, L t = 0) ∧ ∀ t ≤ S, L t = K t := by
  let R := |S| + 1
  let b : ContDiffBump (0 : ℝ) := ⟨R,R+1,by unfold R; positivity,lt_add_one _⟩
  let L (t x : ℝ) := b t * K t x
  have hz (t : ℝ) (ht : t < 0) : L t = 0 := by funext x; simp [L,h.causal _ ht]
  refine ⟨L, ⟨(b.contDiff.comp contDiff_fst).mul h.smooth, ?_, ?_⟩, hz, ?_⟩
  · intro t x
    simp only [L,h.periodic t x]
  · refine ⟨R+1, fun t ht => funext fun x => ?_⟩
    have hb : b t = 0 := b.zero_of_le_dist (by rw [dist_zero_right,norm_eq_abs]; exact ht.le)
    simp [L,hb]
  intro t ht
  rcases lt_or_ge t 0 with ht'|ht'
  · rw [hz t ht', h.causal t ht']
  have hb : b t = 1 := b.one_of_mem_closedBall (by
    rw [Metric.mem_closedBall,dist_zero_right,norm_eq_abs,abs_of_nonneg ht']
    exact ht.trans ((le_abs_self S).trans (lt_add_one _).le))
  funext x
  simp [L,hb]

end GPAM.Six
