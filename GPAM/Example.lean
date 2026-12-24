module

public import GPAM.Causality
public import GPAM.UniquenessEquation
public import GPAM.Blowup
public import GPAM.Seed
public import GPAM.SmoothLift
public import GPAM.RegradingLimits

/-!
# Checked conclusions of the construction

All quantifiers over exponents follow the choice of the same fields.
The result concerns classical solutions, the full-heat negative sector,
and pointwise jets. It does not assert an analytic extension to all
positive symbols or a modelled-distribution fixed point.
-/

@[expose] public section
noncomputable section

open Real Filter Set Topology
open scoped ContDiff

namespace GPAM

variable {F f c : ℝ → ℝ} {T : ℝ} {g : ℂ → ℂ}

namespace Negative

/-- Uniform testing and re-expansion estimates for all negative symbols in
the auxiliary grading. -/
structure ConvergesTo (D : ℕ → Data) (d : Data) (p : ℝ) : Prop where
  range : Set.range symbol = {t : Symbols.Symbol | Symbols.Symbol.degree p t < 0}
  integrated : ∃ C : ℝ, 0 < C ∧ ParabolicHolder d.Q (2-p) C
  potential_converges : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
    ParabolicHolder ((D n).Q - d.Q) (2-p) ε
  testing : ∀ i, ∃ C : ℝ, 0 < C ∧
    Tested (fun z => realise d z (unit i)) (degree p i) C
  testing_error : ∀ i, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
    Tested (fun z => realise (D n) z (unit i) -
      realise d z (unit i)) (degree p i) ε
  distributions : ∀ z i, Tendsto (fun n => realise (D n) z (unit i))
    atTop (𝓝 (realise d z (unit i)))
  reexpansion : ∃ C : ℝ, 0 < C ∧ ∀ w z i, |entry d.Q w z i| ≤
    C * parabolicDist w.1 w.2 z.1 z.2 ^ (degree p i - degree p .driver)
  reexpansion_error : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ w z i,
    |entry (D n).Q w z i - entry d.Q w z i| ≤
      ε * parabolicDist w.1 w.2 z.1 z.2 ^ (degree p i - degree p .driver)

abbrev Convergence (F f c : ℝ → ℝ) (T p : ℝ) : Prop :=
  ConvergesTo (fun n => truncation F f c n T) (limiting F f c T) p

theorem convergence (h : RealBump F f c) (T : ℝ) {p : ℝ} (hp : 1 < p) (hp' : p < 4/3) :
    Convergence F f c T p := by
  obtain ⟨C,hC,hb⟩ := h.heat_limit_holder hp hp'
  have hc (ε : ℝ) (he : 0 < ε) : ∀ᶠ n in atTop,
      ParabolicHolder ((truncation F f c n T).Q - (limiting F f c T).Q) (2-p) ε := by
    obtain ⟨J,hJ⟩ := h.heat_holder_limit hp hp' he
    exact eventually_atTop.2 ⟨J, hJ T⟩
  refine ⟨range_symbol hp hp', ⟨C,hC,hb T⟩, hc, limit_bound h hp hp' T,
    fun i ε hε => eventually_atTop.2 (limit_error h hp hp' T i hε),
    tendsto_realise h T,
    ⟨max 1 C, by positivity, entry_bound (hb T)⟩, ?_⟩
  intro ε hε
  filter_upwards [hc ε hε] with n hn
  exact entry_error hε hn

end Negative

namespace ClassicalBlowup

open Lift

/-- At each point, D can be any table of spatial derivatives of the
integrated symbols on the diagonal. The equation holds independently of it. -/
theorem pointwise_lift (h : ClassicalBlowup F f c T g)
    (d : Grading) (D : Symbols.Forest → ℝ) {t : ℝ} (ht : t ∈ Ico 0 T) (x : ℝ) :
    ∃! U : Jet, U = d.update g D (profile f T t x) (deriv (profile f T t) x) U ∧
      U 1 = profile f T t x ∧ U (Symbols.Forest.integrate 1) = g (profile f T t x) ∧
      d.diagonal g U (noise f T t x) (counterterm c T t x) = heat (profile f T) t x := by
  obtain ⟨U, hU, huniq⟩ := d.exists_unique_jet g D (profile f T t x) (deriv (profile f T t) x)
  obtain ⟨h₁,h₂⟩ := d.low_coefficients hU
  refine ⟨U, ⟨hU,h₁,h₂,?_⟩, fun V hV => huniq V hV.1⟩
  exact (d.diagonal_eq hU _ _).trans (h.renormalised t ht x).symm

end ClassicalBlowup

/-- One driver for every loss of regularity. At each requested β the
auxiliary p is strictly between 1 and min(β,4/3). The algebraic change of
basis preserves the two coefficients used for diagonal evaluation. -/
theorem exists_single_driver_example :
    ∃ F f c T g, ClassicalBlowup F f c T g ∧
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ Negative.Tested
      (fun _ => noiseDistribution f T) (-1-ε) C) ∧
    (∀ β : ℝ, 1 < β → β < 2 → ∃ p : ℝ, Irrational p ∧ 1 < p ∧ p < min β (4/3) ∧
      Negative.Convergence F f c T p ∧
      ∀ J : Symbols.Forest → Symbols.Regrading.Series,
        Function.Bijective (Symbols.Regrading.regrade p β J) ∧
        ∀ v, (Symbols.Regrading.regrade p β J v).coeff 1 = v.coeff 1 ∧
          (Symbols.Regrading.regrade p β J v).coeff (Symbols.Forest.integrate 1) =
            v.coeff (Symbols.Forest.integrate 1)) := by
  obtain ⟨F,f,c,T,g,h⟩ := exists_classical_blowup
  refine ⟨F,f,c,T,g,h,?_,?_⟩
  · intro ε hε
    obtain ⟨C,hC,hb⟩ := h.data.distributions_regularity hε
    exact ⟨C,hC,fun φ hφ δ hδ hd z => (hb T φ hφ δ hδ hd z.1 z.2).1⟩
  intro β hβ hβ'
  obtain ⟨p,hp,hp₀,hp₁⟩ := exists_irrational_btwn (lt_min hβ (by norm_num : (1:ℝ) < 4/3))
  have hl := (lt_min_iff.mp hp₁).1.le
  exact ⟨p,hp,hp₀,hp₁,Negative.convergence h.data T hp₀ (lt_min_iff.mp hp₁).2,fun J =>
    ⟨Symbols.Regrading.regrade_bijective hl hβ' J, Symbols.Regrading.diagonal_coeffs hl hβ' J⟩⟩

end GPAM
