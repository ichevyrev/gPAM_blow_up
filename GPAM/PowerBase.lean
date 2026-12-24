module

public import GPAM.PowerIdentity
public import GPAM.Reconstruction

/-!
# The two starting columns for powers of the integrated noise

Use the analytic limits from §3 for the powers zero and one. These are
the only powers requiring oscillatory estimates in the auxiliary grading.
-/

@[expose] public section
noncomputable section

open Real Filter Topology
namespace GPAM
open Reconstruction

/-- Smooth columns with the potential adjusted by the prescribed remainder. -/
def powerApprox (F f c : ℝ → ℝ) (K : ℝ → ℝ → ℝ) (T : ℝ) (k n : ℕ) : Germ :=
  powerField f c n T (adjustedPotential F f K n T) k

namespace RealBump

variable {F f c : ℝ → ℝ} {K : ℝ → ℝ → ℝ} {p : ℝ}
    (h : RealBump F f c) (hK : BandKernel K)
include h

theorem power_zero (K : ℝ → ℝ → ℝ) (T : ℝ) (hp : 1 < p) (hp' : p < 4/3) :
    ColumnConverges (powerApprox F f c K T 0) (powerDegree p 0) := by
  have he : powerApprox F f c K T 0 = fun n _ _ => truncNoise f n T :=
    funext fun n => powerField_zero f c n T _
  rw [he, show powerDegree p 0 = -p by simp [powerDegree]]
  obtain ⟨C,hC,hb⟩ := h.truncation_bounds hp hp'
  refine ⟨⟨C,hC.le, fun n => CenteredBound.of_testBound
    (fun _ _ => (h.smooth_truncNoise n T).continuous) (fun _ _ => (hb T n).1)⟩, ?_, ?_⟩
  · intro ε hε
    obtain ⟨J,hJ⟩ := h.truncation_cauchy hp hp' hε
    exact ⟨J,fun m hm n hn => CenteredBound.of_testBound
      (fun _ _ => (h.smooth_truncNoise n T).continuous.sub (h.smooth_truncNoise m T).continuous)
      (fun _ _ => (hJ T m hm n hn).1)⟩
  · exact fun _ _ => (h.tendsto_distributions T).1

include hK

theorem power_one (T : ℝ) (hp : 1 < p) (hp' : p < 4/3) :
    ColumnConverges (powerApprox F f c K T 1) (powerDegree p 1) := by
  have he : powerApprox F f c K T 1 =
      fun n => secondLevel f c n T (adjustedPotential F f K n T) :=
    funext fun n => powerField_one f c n T _
  rw [he, show powerDegree p 1 = 2 - 2*p by simp [powerDegree]; ring]
  obtain ⟨C,hC,hb⟩ := h.adjusted_second_bound hK hp hp'
  obtain ⟨B,hB,hu⟩ := h.adjustedPotential_bounds hK
  refine ⟨⟨C,hC.le,hb T⟩, h.secondLevel_cauchy hp hp' hB (fun n => (hu T n).1) ?_, ?_⟩
  · intro η hη
    obtain ⟨J,hJ⟩ := h.adjustedPotential_cauchy hK hη
    exact ⟨J,fun m hm n hn => (hJ T m hm n hn).1⟩
  · intro s y
    apply tendsto_nhds_limUnder
    exact ⟨_, (Negative.adjusted_realise_tendsto h hK T (s,y) .product).congr
      fun n => Negative.adjusted_realise h hK T n (s,y)⟩

theorem adjusted_holder_bounds (T : ℝ) (hp : 1 < p) (hp' : p < 4/3) :
    (∃ C : ℝ, 0 < C ∧ ∀ n, ParabolicHolder (adjustedPotential F f K n T) (2-p) C) ∧
    ∀ ε : ℝ, 0 < ε → ∃ J : ℕ, ∀ m ≥ J, ∀ n ≥ J,
      ParabolicHolder (adjustedPotential F f K n T - adjustedPotential F f K m T) (2-p) ε := by
  obtain ⟨B,hB,hb⟩ := h.adjustedPotential_bounds hK
  obtain ⟨C,hC,hc⟩ := h.holder_Q hp hp' hB
  refine ⟨⟨C,hC,fun n => hc T n _ (hb T n).1 (hb T n).2⟩, ?_⟩
  intro ε hε
  refine h.holder_Q_cauchy (T := T) hp hp' ?_ hε
  intro η hη
  obtain ⟨J,hJ⟩ := h.adjustedPotential_cauchy hK hη
  exact ⟨J,hJ T⟩

end RealBump
end GPAM
