module

public import GPAM.Negative
public import GPAM.ProductDistribution

/-!
# The negative sector for the full heat potential

The distributional limit and the quantitative estimates below refer to
the same realization. The completed model on all symbols is a further step.
-/

@[expose] public section
noncomputable section

open Real Filter Set Topology

namespace GPAM.Negative

def truncation (F f c : ℝ → ℝ) (N : ℕ) (T : ℝ) : Data where
  noise := inducedDistribution (truncNoise f N T)
  spatial := xNoise f N T
  product := inducedDistribution (truncProduct F f c N T)
  Q := heatPotential F N T

def limiting (F f c : ℝ → ℝ) (T : ℝ) : Data where
  noise := noiseDistribution f T
  spatial := xNoiseLimit f T
  product := productDistribution F f c T
  Q := holderLimit (fun N => heatPotential F N T)

def field (F f c : ℝ → ℝ) (N : ℕ) (T : ℝ) : Basis → ℝ → ℝ → Field
  | .driver => fun _ _ => truncNoise f N T
  | .space => coordinate (truncNoise f N T)
  | .product => secondLevel f c N T (heatPotential F N T)

variable {F f c : ℝ → ℝ} {p : ℝ} (h : RealBump F f c)
include h

theorem realise_truncation (n : ℕ) (T : ℝ) (z : Point) (i : Basis) :
    realise (truncation F f c n T) z (unit i) =
      inducedDistribution (field F f c n T i z.1 z.2) := by
  cases i with
  | driver => simp [realise, unit, truncation, field]
  | space => simp [realise, unit, truncation, field, h.coordinate_distribution]
  | product =>
    have he : secondLevel f c n T (heatPotential F n T) z.1 z.2 =
        truncProduct F f c n T - heatPotential F n T z.1 z.2 • truncNoise f n T := by
      funext t x
      simp only [truncProduct, secondLevel, Pi.sub_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hc : Continuous (heatPotential F n T z.1 z.2 • truncNoise f n T).uncurry :=
      (h.smooth_truncNoise n T).continuous.const_smul (heatPotential F n T z.1 z.2)
    simp [realise, unit, truncation, field, he,
      inducedDistribution_sub (h.continuous_truncProduct n T) hc, inducedDistribution_smul]

theorem tendsto_realise (T : ℝ) (z : Point) (i : Basis) :
    Tendsto (fun n => realise (truncation F f c n T) z (unit i)) atTop
      (𝓝 (realise (limiting F f c T) z (unit i))) := by
  simp_rw [realise_truncation h]
  cases i with
  | driver =>
    simpa [field, realise, unit, limiting] using (h.tendsto_distributions T).1
  | space =>
    simpa [field, realise, unit, limiting] using h.tendsto_coordinate T z.1 z.2
  | product =>
    simpa [field, realise, unit, limiting, secondDistribution] using
      h.tendsto_secondDistribution T z.1 z.2

theorem field_bound (hp : 1 < p) (hp' : p < 4/3) (i : Basis) :
    ∃ C : ℝ, 0 < C ∧ ∀ T N, CenteredBound (field F f c N T i) (degree p i) C := by
  cases i with
  | driver =>
    obtain ⟨C,hC,hb⟩ := h.truncation_bounds hp hp'
    exact ⟨C,hC,fun T N => CenteredBound.of_testBound
      (fun _ _ => (h.smooth_truncNoise N T).continuous) (fun _ _ => (hb T N).1)⟩
  | space => exact h.coordinate_bounds hp hp'
  | product => exact h.heat_second_bound hp hp'

theorem field_cauchy (hp : 1 < p) (hp' : p < 4/3) (T : ℝ) (i : Basis) :
    CenteredCauchy (fun N => field F f c N T i) (degree p i) := by
  cases i with
  | driver =>
    intro ε hε
    obtain ⟨J,hJ⟩ := h.truncation_cauchy hp hp' hε
    exact ⟨J, fun m hm n hn => CenteredBound.of_testBound
      (fun _ _ => (h.smooth_truncNoise n T).continuous.sub (h.smooth_truncNoise m T).continuous)
      (fun _ _ => (hJ T m hm n hn).1)⟩
  | space => exact h.coordinate_cauchy T hp hp'
  | product =>
    obtain ⟨_,hB,hb⟩ := h.heatPotential_bounds
    refine h.secondLevel_cauchy hp hp' hB (fun n => (hb T n).1) ?_
    intro η hη
    obtain ⟨J,hJ⟩ := h.heatPotential_cauchy hη
    exact ⟨J, fun m hm n hn => (hJ T m hm n hn).1⟩

omit h in
def Tested (d : Point → PlaneDistribution) (a C : ℝ) : Prop :=
  ∀ φ : PlaneTest, ∀ hφ : UnitTest (fun t x => φ (t,x)),
    ∀ δ : ℝ, ∀ hδ : 0 < δ, δ ≤ 1 → ∀ z : Point,
      |d z (φ.rescaled hφ hδ z.1 z.2)| ≤ C * δ ^ a

omit h in
theorem tested_of_bound {u : ℝ → ℝ → Field} {a C : ℝ} (hb : CenteredBound u a C) :
    Tested (fun z => inducedDistribution (u z.1 z.2)) a C := by
  intro φ hφ δ hδ hd z
  rw [PlaneTest.induced_rescaled (hb.continuous z.1 z.2)]
  exact hb.bound _ hφ δ hδ hd z.1 z.2

theorem limit_bound (hp : 1 < p) (hp' : p < 4/3) (T : ℝ) (i : Basis) :
    ∃ C : ℝ, 0 < C ∧ Tested (fun z => realise (limiting F f c T) z (unit i)) (degree p i) C := by
  obtain ⟨C, hC, hb⟩ := field_bound h hp hp' i
  refine ⟨C, hC, fun φ hφ δ hδ hd z => ?_⟩
  have he : Continuous (fun d : PlaneDistribution => d (φ.rescaled hφ hδ z.1 z.2)) :=
    continuous_eval_const _
  apply le_of_tendsto ((he.tendsto _).comp (tendsto_realise h T z i)).abs
  filter_upwards with n
  simp only [Function.comp_apply, realise_truncation h]
  exact tested_of_bound (hb T n) φ hφ δ hδ hd z

theorem limit_error (hp : 1 < p) (hp' : p < 4/3) (T : ℝ) (i : Basis) {ε : ℝ} (hε : 0 < ε) :
    ∃ J : ℕ, ∀ n ≥ J, Tested (fun z => realise (truncation F f c n T) z (unit i) -
      realise (limiting F f c T) z (unit i)) (degree p i) ε := by
  obtain ⟨J,hJ⟩ := field_cauchy h hp hp' T i ε hε
  obtain ⟨_, _, hb⟩ := field_bound h hp hp' i
  refine ⟨J, ?_⟩
  intro n hn φ hφ δ hδ hd z
  have he : Continuous (fun d : PlaneDistribution => d (φ.rescaled hφ hδ z.1 z.2)) :=
    continuous_eval_const _
  apply le_of_tendsto ((he.tendsto _).comp (tendsto_const_nhds.sub (tendsto_realise h T z i))).abs
  filter_upwards [eventually_ge_atTop J] with m hm
  simp only [Function.comp_apply, realise_truncation h]
  rw [← inducedDistribution_sub ((hb T n).continuous z.1 z.2) ((hb T m).continuous z.1 z.2)]
  exact tested_of_bound (hJ m hm n hn) φ hφ δ hδ hd z

end GPAM.Negative
