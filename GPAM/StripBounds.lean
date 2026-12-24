module

public import GPAM.CanonicalBounds
public import GPAM.LocalKernel
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Model estimates on compact time strips

Testing a positive column at scale at most one uses the potential through
one time unit above the centre. The forcing columns only require agreement
at the centre once the uncentred distributions agree.
-/

public section

open Real Set
namespace GPAM.Six
open Negative

/-- Bounds for all six columns and their common re-expansion entries,
with base points in the strip `|t| ≤ R`. -/
structure StripBounds (R : ℝ) (d : Data) (β : ℝ) : Prop where
  forcing : ∀ i, ∃ C : ℝ, 0 < C ∧ TestedOn R (fun z => realise d z (unit i)) (degree β i) C
  solution : ∀ i, ∃ C : ℝ, 0 < C ∧
    TestedOn R (fun z => positive d z (unit i)) (positiveDegree β i) C
  reexpansion : ∃ C : ℝ, 0 < C ∧ ∀ (w z : Point) i, |w.1| ≤ R → |z.1| ≤ R →
    |entry d.Q w z i| ≤ C * parabolicDist w.1 w.2 z.1 z.2 ^ (degree β i - degree β .driver)

namespace SameBelow

variable {d e : Data} {R S β : ℝ}

private theorem entry_eq_of_eq {w z : Point} (hw : d.Q w.1 = e.Q w.1)
    (hz : d.Q z.1 = e.Q z.1) (i : Basis) : entry d.Q w z i = entry e.Q w z i := by
  cases i <;> simp only [entry, hw, hz]

theorem entry_eq (h : SameBelow S d e) {w z : Point} (hw : w.1 ≤ S) (hz : z.1 ≤ S)
    (i : Basis) : entry d.Q w z i = entry e.Q w z i :=
  entry_eq_of_eq (h.potential w.1 hw) (h.potential z.1 hz) i

private theorem positive_eq_of_eq (h : ∀ t, |t| ≤ R+1 → d.Q t = e.Q t)
    (hc : Continuous d.Q.uncurry) (he : Continuous e.Q.uncurry) (i : Basis)
    (φ : PlaneTest) (hφ : UnitTest (fun t x => φ (t,x))) {δ : ℝ} (hδ : 0 < δ) (hd : δ ≤ 1)
    (z : Point) (hz : |z.1| ≤ R) :
    positive d z (unit i) (φ.rescaled hφ hδ z.1 z.2) =
      positive e z (unit i) (φ.rescaled hφ hδ z.1 z.2) := by
  rw [positive, positive,
    PlaneTest.induced_rescaled (u := Function.curry (evaluate d z (unit i)))
      (evaluate_continuous hc z _),
    PlaneTest.induced_rescaled (u := Function.curry (evaluate e z (unit i)))
      (evaluate_continuous he z _), testPair, testPair]
  refine congrArg (fun f : ℝ → ℝ => ∫ t, f t) (funext fun t =>
    congrArg (fun g : ℝ → ℝ => ∫ x, g x) (funext fun x => ?_))
  by_cases ht : t ∈ Icc (z.1 - δ^2) (z.1 + δ^2)
  · have htz : |t| ≤ R+1 := abs_le.mpr ⟨
      by linarith [ht.1, (abs_le.mp hz).1, pow_le_one₀ hδ.le hd (n := 2)],
      by linarith [ht.2, (abs_le.mp hz).2, pow_le_one₀ hδ.le hd (n := 2)]⟩
    simp [Function.curry, evaluate, translate, h t htz, h z.1 (hz.trans (lt_add_one _).le)]
  simp only [hφ.scaledTest_time_zero hδ ht, mul_zero]

private theorem on_strip (h : SameBelow S d e) (hR : R+1 ≤ S) (t : ℝ) (ht : |t| ≤ R+1) :
    d.Q t = e.Q t :=
  h.potential t ((le_abs_self t).trans (ht.trans hR))

theorem positive_eq (h : SameBelow S d e) (hR : R+1 ≤ S)
    (hc : Continuous d.Q.uncurry) (he : Continuous e.Q.uncurry) (i : Basis)
    (φ : PlaneTest) (hφ : UnitTest (fun t x => φ (t,x))) {δ : ℝ} (hδ : 0 < δ) (hd : δ ≤ 1)
    (z : Point) (hz : |z.1| ≤ R) :
    positive d z (unit i) (φ.rescaled hφ hδ z.1 z.2) =
      positive e z (unit i) (φ.rescaled hφ hδ z.1 z.2) :=
  positive_eq_of_eq (h.on_strip hR) hc he i φ hφ hδ hd z hz

theorem realise_eq (h : SameBelow S d e) {z : Point} (hz : z.1 ≤ S) (i : Basis) :
    realise d z (unit i) = realise e z (unit i) := by
  simp only [realise, h.noise, h.spatial, h.product, h.potential _ hz]

private theorem strip_bounds_of_eq (h : ∀ t, |t| ≤ R+1 → d.Q t = e.Q t)
    (hf : ∀ z : Point, |z.1| ≤ R → ∀ i, realise d z (unit i) = realise e z (unit i))
    (hc : Continuous d.Q.uncurry) (he : Continuous e.Q.uncurry) (hb : ModelBounds e β) :
    StripBounds R d β := by
  refine ⟨fun i => (hb.forcing i).imp fun C ⟨hC, h₁⟩ => ⟨hC, fun φ hφ δ hδ hd z hz => ?_⟩,
    fun i => (hb.solution i).imp fun C ⟨hC, h₂⟩ => ⟨hC, fun φ hφ δ hδ hd z hz => ?_⟩,
    hb.reexpansion.imp fun C ⟨hC, h₃⟩ => ⟨hC, fun w z i hw hz => ?_⟩⟩
  · simpa only [hf z hz i] using h₁ φ hφ δ hδ hd z
  · simpa only [positive_eq_of_eq h hc he i φ hφ hδ hd z hz] using h₂ φ hφ δ hδ hd z
  · simpa only [entry_eq_of_eq (w := w) (z := z) (d := d) (e := e)
      (h _ (hw.trans (lt_add_one _).le)) (h _ (hz.trans (lt_add_one _).le)) i] using h₃ w z i

theorem strip_bounds (h : SameBelow S d e) (hR : R+1 ≤ S)
    (hc : Continuous d.Q.uncurry) (he : Continuous e.Q.uncurry) (hb : ModelBounds e β) :
    StripBounds R d β :=
  strip_bounds_of_eq (h.on_strip hR)
    (fun z hz => h.realise_eq ((le_abs_self z.1).trans (hz.trans ((lt_add_one R).le.trans hR))))
    hc he hb

end SameBelow

namespace CanonicalLift

variable {K ξ : Negative.Field} {d : Data} {β : ℝ}

/-- The cutoff preserves the potential on the test region and the product
with the driver on the entire cover. -/
private theorem cutoff (h : CanonicalLift K ξ d) (R : ℝ) :
    ∃ Q : Negative.Field, BandKernel Q ∧ (∀ t, |t| ≤ R+1 → d.Q t = Q t) ∧ d.Q * ξ = Q * ξ := by
  obtain ⟨M, hM⟩ := h.smooth.band
  let T := |M| + |R| + 1
  let b : ContDiffBump (0 : ℝ) := ⟨T, T+1, by unfold T; positivity, lt_add_one T⟩
  let Q (t x : ℝ) := b t * d.Q t x
  have hs (t : ℝ) (ht : |t| ≤ T) : d.Q t = Q t :=
    funext fun x => by simp only [Q, b.one_of_mem_closedBall
      (show t ∈ Metric.closedBall 0 b.rIn by simpa [Real.dist_eq, b] using ht), one_mul]
  refine ⟨Q, ⟨(b.contDiff.comp contDiff_fst).mul h.potential,
    fun t x => by simp only [Q, h.periodic t x], T+1, fun t ht => ?_⟩,
    fun t ht => hs t (ht.trans (add_le_add
      ((le_abs_self R).trans (le_add_of_nonneg_left (abs_nonneg M))) le_rfl)), ?_⟩
  · exact funext fun x => by simp [Q, b.zero_of_le_dist
      (show b.rOut ≤ dist t 0 by simpa [Real.dist_eq, b] using ht.le)]
  · exact funext fun t => (le_or_gt |t| M).elim
      (fun ht => by simp only [Pi.mul_apply, hs t (ht.trans
        ((le_abs_self M).trans ((le_add_of_nonneg_right (abs_nonneg R)).trans (lt_add_one _).le)))])
      (fun ht => by simp [hM t ht])

/-- No growth condition on the potential at large times is needed for
compact-strip model bounds. -/
theorem strip_bounds (h : CanonicalLift K ξ d) (κ R : ℝ) (hb : 1 < β) (hb' : β < 4/3) :
    StripBounds R (renorm κ d) β := by
  obtain ⟨Q, hQ, hs, hp⟩ := h.cutoff R
  obtain ⟨B,hB,hd⟩ := hQ.derivativeBound
  obtain ⟨C,hC,hc⟩ := hQ.bounded
  have hm := canonical_model_bounds h.smooth hQ.smooth.continuous κ hb hb'
    ⟨2 * (B+C), by positivity, (hd.mono (le_add_of_nonneg_right hC.le)).holder
      (by linarith) (by linarith) (by positivity)
      (fun t x => (hc t x).trans (le_add_of_nonneg_left hB.le))⟩
  rw [h.lift]
  refine SameBelow.strip_bounds_of_eq (e := renorm κ (canonical ξ Q)) hs
    (fun z hz i => ?_) h.potential.continuous hQ.smooth.continuous hm
  simp only [realise, renorm, canonical, hp, hs z.1 (hz.trans (lt_add_one _).le)]

end CanonicalLift
end GPAM.Six
