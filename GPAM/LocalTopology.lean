module

public import GPAM.CanonicalModel

/-! # The model topology on compact time intervals

Only the forcing test estimate is localised. The potential and the
re-expansion estimates below hold on the entire cover. -/

@[expose] public section
noncomputable section

open Real Filter Topology
namespace GPAM.Six
open Negative

/-- Hairer's model seminorm on the strip |t| ≤ R, with no restriction
on space. Only the centre is required to lie in the strip. -/
def TestedOn (R : ℝ) (u : Point → PlaneDistribution) (a C : ℝ) : Prop :=
  ∀ φ : PlaneTest, ∀ hφ : UnitTest (fun t x => φ (t,x)),
    ∀ δ : ℝ, ∀ hδ : 0 < δ, δ ≤ 1 → ∀ z : Point, |z.1| ≤ R →
      |u z (φ.rescaled hφ hδ z.1 z.2)| ≤ C * δ ^ a

/-- The two estimates needed for the diagonal argument. -/
structure Close (R β ε : ℝ) (d e : Data) : Prop where
  potential : ParabolicHolder (d.Q - e.Q) (2-β) ε
  testing : ∀ i, TestedOn R (fun z => realise d z (unit i) - realise e z (unit i))
    (degree β i) ε

variable {d e f : Data} {R S β b ε η : ℝ} {D E : ℕ → Data}

theorem Close.trans (h : Close R β ε d e) (k : Close R β η e f) :
    Close R β (ε+η) d f := by
  refine ⟨by simpa only [sub_add_sub_cancel] using h.potential.add k.potential, ?_⟩
  intro i φ hφ δ hδ hd z hz
  have ha := h.testing i φ hφ δ hδ hd z hz
  have hb := k.testing i φ hφ δ hδ hd z hz
  rw [add_mul]
  let ψ := φ.rescaled hφ hδ z.1 z.2
  exact (abs_sub_le (realise d z (unit i) ψ) (realise e z (unit i) ψ)
    (realise f z (unit i) ψ)).trans (add_le_add ha hb)

theorem Close.mono (h : Close R b ε d e) (hR : S ≤ R) (hb : b ≤ β) (hb' : β < 2)
    (hε : 0 < ε) (he : 2*ε ≤ η) : Close S β η d e := by
  have he' : ε ≤ η := by linarith
  refine ⟨⟨fun t x => (h.potential.bound t x).trans he', ?_⟩, ?_⟩
  · intro t x s y
    have hd := parabolicDist_nonneg t x s y
    rcases le_total (parabolicDist t x s y) 1 with hm | hm
    · exact (h.potential.holder t x s y).trans
        (mul_le_mul he' (rpow_le_rpow_of_exponent_ge' hd hm (by linarith)
          (by linarith)) (by positivity) (hε.le.trans he'))
    exact (abs_sub ..).trans (((add_le_add (h.potential.bound t x)
      (h.potential.bound s y)).trans (by linarith : ε+ε ≤ η)).trans
        (le_mul_of_one_le_right (hε.le.trans he') (one_le_rpow hm (by linarith))))
  intro i φ hφ δ hδ hd z hz
  have hl : degree β i ≤ degree b i := by cases i <;> simp only [degree] <;> linarith
  exact (h.testing i φ hφ δ hδ hd z (hz.trans hR)).trans
    (mul_le_mul he' (rpow_le_rpow_of_exponent_ge hδ hd hl) (by positivity) (hε.le.trans he'))

theorem ModelConvergence.close (h : ModelConvergence D d β) (R : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, Close R β ε (D n) d := by
  filter_upwards [h.negative.potential_converges ε hε,
    h.negative.testing_error .driver ε hε, h.negative.testing_error .space ε hε,
    h.negative.testing_error .product ε hε] with n hn h₁ h₂ h₃
  refine ⟨hn, ?_⟩
  intro i φ hφ δ hδ hd z _
  cases i
  · exact h₁ φ hφ δ hδ hd z
  · exact h₂ φ hφ δ hδ hd z
  · exact h₃ φ hφ δ hδ hd z

end GPAM.Six
