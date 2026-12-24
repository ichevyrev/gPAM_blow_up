module

public import GPAM.Multiplier

/-!
# Testing functions depending on the base point

This file packages the estimates for sums of base-point dependent terms.
The scale is at most one as in the second-level bound of §3.
-/

@[expose] public section
noncomputable section

open MeasureTheory Real

namespace GPAM

/-- Uniform testing at the same center that is used to define the integrand. -/
structure CenteredBound (G : ℝ → ℝ → ℝ → ℝ → ℝ) (a C : ℝ) : Prop where
  continuous : ∀ s y, Continuous (G s y).uncurry
  bound : ∀ φ : ℝ → ℝ → ℝ, UnitTest φ → ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ s y : ℝ,
    |testPair (G s y) φ δ s y| ≤ C * δ ^ a

variable {G H : ℝ → ℝ → ℝ → ℝ → ℝ} {a B C D : ℝ}

namespace CenteredBound

theorem mono (h : CenteredBound G a C) (hCD : C ≤ D) : CenteredBound G a D :=
  ⟨h.continuous, fun φ hφ δ hδ hd s y =>
    (h.bound φ hφ δ hδ hd s y).trans (mul_le_mul_of_nonneg_right hCD (by positivity))⟩

theorem of_testBound (hc : ∀ s y, Continuous (G s y).uncurry)
    (hb : ∀ s y, TestBound (G s y) a C) : CenteredBound G a C :=
  ⟨hc, fun φ hφ δ hδ _ s y => hb s y φ hφ δ hδ s y⟩

theorem neg (h : CenteredBound G a C) : CenteredBound (-G) a C := by
  refine ⟨fun s y => (h.continuous s y).neg, ?_⟩
  intro φ hφ δ hδ hd s y
  simpa only [testPair, Pi.neg_apply, integral_neg, neg_mul, abs_neg]
    using h.bound φ hφ δ hδ hd s y

theorem sub (hG : CenteredBound G a C) (hH : CenteredBound H a D) :
    CenteredBound (G - H) a (C + D) := by
  refine ⟨fun s y => (hG.continuous s y).sub (hH.continuous s y), ?_⟩
  intro φ hφ δ hδ hd s y
  rw [Pi.sub_apply, Pi.sub_apply,
    testPair_sub (hG.continuous s y) (hH.continuous s y) hφ hδ, add_mul]
  exact (abs_sub _ _).trans (add_le_add (hG.bound φ hφ δ hδ hd s y)
    (hH.bound φ hφ δ hδ hd s y))

theorem add (hG : CenteredBound G a C) (hH : CenteredBound H a D) :
    CenteredBound (G + H) a (C + D) := by
  simpa only [sub_neg_eq_add] using hG.sub hH.neg

end CenteredBound

/-- A family of smooth increments. The auxiliary parameter `y` allows one
to fix the spatial position of the potential at the test center. -/
def incrementProduct (Y : ℝ → ℝ → ℝ → ℝ) (g : ℝ → ℝ → ℝ) (s y t x : ℝ) : ℝ :=
  (Y y t x - Y y s y) * g t x

variable {Y V : ℝ → ℝ → ℝ → ℝ} {g k : ℝ → ℝ → ℝ} {p : ℝ}

/-- The factor `δ` gained from the increment suffices for the second-level estimate. -/
theorem TestBound.centered_increment (hg : TestBound g (-p) C) (hgc : Continuous g.uncurry)
    (hY : ∀ y, DerivativeBound (Y y) B) (hB : 0 < B) (hC : 0 ≤ C) (hp : 1 < p) :
    CenteredBound (incrementProduct Y g) (2 - 2 * p) (8 * B * C) := by
  refine ⟨fun _ y => ((hY y).continuous.sub continuous_const).mul hgc, ?_⟩
  intro φ hφ δ hδ hd s y
  exact (hg.mul_increment (hY y) hB hφ hδ hd s y).trans
    (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_ge hδ hd (by linarith)) (by positivity))

theorem centered_increment_difference {b d : ℝ}
    (hg : TestBound (g - k) (-p) d) (hk : TestBound k (-p) C)
    (hgc : Continuous g.uncurry) (hkc : Continuous k.uncurry)
    (hY : ∀ y, DerivativeBound (Y y) B) (hV : ∀ y, DerivativeBound (Y y - V y) b)
    (hB : 0 < B) (hb : 0 < b) (hC : 0 ≤ C) (hd : 0 ≤ d) (hp : 1 < p) :
    CenteredBound (incrementProduct Y g - incrementProduct V k)
      (2 - 2 * p) (8 * B * d + 8 * b * C) := by
  have he : incrementProduct Y g - incrementProduct V k =
      incrementProduct Y (g - k) + incrementProduct (Y - V) k := by
    funext s y t x
    simp only [Pi.sub_apply, Pi.add_apply, incrementProduct]
    ring
  rw [he]
  exact (hg.centered_increment (hgc.sub hkc) hY hB hd hp).add
    (hk.centered_increment (Y := Y - V) hkc hV hb hC hp)

end GPAM
