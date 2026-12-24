module

public import GPAM.CanonicalDensity
public import GPAM.CanonicalChange
public import GPAM.GlobalLimit

/-!
# Choosing one renormalised sequence on the entire cylinder

Choose the test strip and source band before selecting the auxiliary
compact-time kernel. Both models compared on the strip are then restored
to the fixed remainder K. The cutoff is independent of the wave frequency.
-/

@[expose] public section
noncomputable section

open Real Filter Topology
namespace GPAM.Six
open Negative

variable {F f c : ℝ → ℝ} {K : Field} {T R S β b ε η : ℝ} {d e : Data}

namespace Osc

/-- Two models can be compared on the strip by replacing their integrated
coordinates after the last possible test time. -/
def Compared (R β ε : ℝ) (d e : Data) : Prop :=
  ∃ S : ℝ, R+1 ≤ S ∧ ∃ x y : Data, SameBelow S d x ∧ SameBelow S e y ∧
    Continuous x.Q.uncurry ∧ Continuous y.Q.uncurry ∧ Close R β ε x y

theorem Compared.mono (h : Compared R b ε d e) (hR : S ≤ R)
    (hb : b ≤ β) (hb' : β < 2) (hε : 0 < ε) (he : 2*ε ≤ η) :
    Compared S β η d e := by
  obtain ⟨M,hM,x,y,hx,hy,hc,hd,h⟩ := h
  exact ⟨M, by linarith,x,y,hx,hy,hc,hd,h.mono hR hb hb' hε he⟩

/-- First approximate the limit by a smooth model with space-time
subtraction. Then replace this subtraction by a single constant. -/
theorem approximate_limit (h : RealBump F f c) (hK : Remainder K) (T R : ℝ)
    (hb : 1 < β) (hb' : β < 4/3) (he : 0 < ε) :
    ∃ (ζ : Field) (κ : ℝ) (Z : Data), CanonicalLift K ζ Z ∧ R < κ ∧
      Compared R β ε (renorm κ Z) (adjustedLimit F f c K T) := by
  let S := |T| + (log 2)⁻¹ + |R| + 2
  have hp := inv_pos.mpr (log_pos one_lt_two)
  have ht : T ≤ S := by unfold S; linarith [le_abs_self T, abs_nonneg R]
  have hr : R+1 ≤ S := by unfold S; linarith [le_abs_self R, abs_nonneg T]
  obtain ⟨L,hL,_,hl⟩ := hK.cut (S+S)
  have hd := limit_sameBelow (K := K) (L := L) F f c ht (fun t h₁ => hl t
    (by unfold S at *; linarith [neg_le_abs T,abs_nonneg R]))
  have hconv := model_convergence h hL T hb hb'
  -- Keep the intermediate truncations cofinal as the strips increase.
  obtain ⟨m,hm,_⟩ := ((hconv.close R (half_pos he)).and
    (eventually_ge_atTop ⌈R⌉₊)).exists
  have hs := smooth_model h hL T m
  obtain ⟨B,_,hB⟩ := hs.compact_fields.2.bounded
  let κ := max B R + 1
  have hκ (t x : ℝ) : truncCounterterm c m T t x < κ :=
    ((le_abs_self _).trans ((hB t x).trans (le_max_left ..))).trans_lt (lt_add_one _)
  obtain ⟨ζ,z,hz,hclose,hband⟩ := approximate hs hL
    (h.adjustedPotential_derivativeBound hL m T) hκ R hb hb' (half_pos he)
  obtain ⟨Z,hZ,hz'⟩ := change_canonical hK hL hband (le_refl S) hl hz
  obtain ⟨_,_,hq⟩ := hconv.negative.integrated
  have heq : SameBelow S (renorm κ Z) (renorm κ z) :=
    ⟨hz'.noise,hz'.spatial,by simp only [renorm,hz'.product],hz'.potential⟩
  refine ⟨ζ,κ,Z,hZ,(le_max_right ..).trans_lt (lt_add_one _), S, hr,
    renorm κ z,_,heq,hd,hz.potential.continuous,continuous_potential (by linarith) hq,?_⟩
  simpa only [add_halves] using hclose.trans hm

theorem diagonal (h : RealBump F f c) (hK : Remainder K) (T : ℝ) :
    ∃ (ζ : ℕ → Field) (κ : ℕ → ℝ) (Z : ℕ → Data),
      (∀ n, CanonicalLift K (ζ n) (Z n)) ∧ Tendsto κ atTop atTop ∧
      ∀ β : ℝ, 1 < β → β < 4/3 → ∀ R ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
        Compared R β ε (renorm (κ n) (Z n)) (adjustedLimit F f c K T) := by
  choose ζ κ Z hl hk hc using fun n : ℕ => approximate_limit h hK T n
    (grading_range n).1 (grading_range n).2 (tolerance_pos n)
  refine ⟨ζ,κ,Z,hl,tendsto_atTop_mono (fun n => (hk n).le) tendsto_natCast_atTop_atTop,?_⟩
  intro β hb hb' R ε he
  filter_upwards [eventually_parameters R hb he] with n hn
  exact (hc n).mono hn.1 hn.2.1 (by linarith) (tolerance_pos n) hn.2.2

end Osc
end GPAM.Six
