module

public import GPAM.IntegrationBounds
public import GPAM.MildBlowup
public import GPAM.PowerPast
public import GPAM.EndpointConsequences
public import GPAM.UniformRegrading
public import GPAM.SixCounterexample
public import GPAM.StripConvergence
public import GPAM.AllTimes
public import GPAM.BesovTests
public import GPAM.EntireModel
public import GPAM.NestedIntegration
public import GPAM.ActualIntegration
public import GPAM.SpatialProposition
public import GPAM.PaperEstimates
public import GPAM.SourceIntervals
public import GPAM.FourierResponse
public import GPAM.SmoothPairBounds
public import GPAM.SpatialSchauderIdentity
public import GPAM.SpatialRates
public import GPAM.MovingProduct

/-!
# The one-driver example

Theorem `exists_gpam_blowup_global` proves Theorem 1.1 and global
existence for every canonical approximation in the same statement.
The separate power-family statement records additional estimates at
rougher gradings, without asserting a fixed point at those gradings.
-/

public section

open Set Real Filter Topology
open scoped ContDiff
namespace GPAM

/-- The zero remainder gives the full periodic heat convention. -/
theorem Six.Remainder.zero : Six.Remainder (fun _ _ => 0) :=
  ⟨contDiff_const, fun _ _ => rfl, fun _ _ => rfl⟩

/-- Theorem 1.1, global mild solvability for the canonical approximations
and stability of the truncations of Proposition 4.1. There is one time, one
coefficient, one driver and one trajectory. Fixing the smooth remainder
then determines a single choice of models and global approximating
solutions for all exponents. The bounded-derivative condition is used
only for the additional global bounds and Schwartz-space conclusions. -/
theorem exists_gpam_blowup_global :
    ∃ (T : ℝ) (g : ℂ → ℂ) (a : ℝ → ℂ) (ξ : PlaneDistribution) (u : Six.State)
      (x C : Negative.Field),
      0 < T ∧ ContDiff ℝ ∞ g ∧
      (∀ j : ℕ, ∃ B : ℝ, ∀ z, ‖iteratedFDeriv ℝ j g z‖ ≤ B) ∧
      ContDiff ℝ ∞ a ∧ Function.Periodic a (2*π) ∧ u 0 = a ∧
      (∀ φ : PlaneTest, ξ (φ.translateSpace (2*π)) = ξ φ) ∧
      (∀ ε : ℝ, 0 < ε → ∃ B : ℝ, 0 < B ∧ Negative.Tested (fun _ => ξ) (-1-ε) B) ∧
      SpatialDriver ξ x T ∧ FailsEndpoint ξ T ∧
      (∃ B : ℝ, ∀ t ∈ Ico 0 T, ∀ y, ‖u t y - radial T t y‖ ≤ B) ∧
      (∀ M : ℝ, ∀ᶠ t in 𝓝[<] T, ∀ y, M < ‖u t y‖) ∧
      (∃ D : PlaneDistributionTwo, (∀ φ : PlaneTest, D (PlaneTestTwo.ofSmooth φ) = ξ φ) ∧
        (∀ ε : ℝ, 0 < ε → ∃ B : ℝ, 0 < B ∧ TestedTwo D (-1-ε) B) ∧
        ∀ B : ℝ, ¬ TestedTwo D (-1) B) ∧
      (∀ t, Function.Periodic (u t) (2*π)) ∧
      (∀ t ∈ Ico 0 T, ∀ y, C t y • g (u t y) = 0 ∧ heat u t y = x t y • g (u t y)) ∧
      ∀ K : Negative.Field, Six.Remainder K →
      ∃ (d : Negative.Data) (ζ : ℕ → Negative.Field) (κ : ℕ → ℝ)
        (Z : ℕ → Negative.Data) (v : ℕ → Six.State) (U : Six.Jet),
        d.noise = ξ ∧ Six.Admissible d K T ∧ Six.PeriodicModel d ∧
        Six.CausalIntegration d K T ∧
        Six.SingularIntegration d (Moment.periodize Moment.heat.uncurry - K) T ∧
        Six.SmoothWindow d x C T ∧ U.u = u ∧
        (∀ n, Six.CanonicalLift K (ζ n) (Z n)) ∧ Tendsto κ atTop atTop ∧
        (∀ n, Six.ModelIdentities (Six.renorm (κ n) (Z n)) ∧
          Six.PeriodicModel (Six.renorm (κ n) (Z n))) ∧
        (∀ M : ℝ, ∀ᶠ n in atTop, ∃ t x, M < |ζ n t x|) ∧
        (∀ n, GlobalEquation (ζ n) (fun _ _ => κ n) g a (v n)) ∧
        (∀ n z i, Negative.realise (Six.renorm (κ n) (Z n)) z (Negative.unit i) =
          inducedDistribution (Six.columnValue (ζ n) (fun _ _ => κ n) (Z n).Q z i)) ∧
        (Six.BoundedPartials K → Six.TemperedModel d ∧
          ∀ n, Six.TemperedModel (Six.renorm (κ n) (Z n))) ∧
        (∀ χ, Moment.Cutoff χ → K = Moment.periodize (Moment.remainder χ) →
          Six.Integration.RealisesIntegrals (Moment.localKernel χ) d.Q x C T) ∧
        (∃ Ξ B w, Six.Stabilising K d g a u T Ξ B w) ∧
        (∃ F f c, ClassicalBlowup F f c T g ∧ x = noise f T ∧ C = counterterm c T ∧
          u = profile f T ∧ d = Negative.adjustedLimit F f c K T ∧
          ∀ β : ℝ, 1 < β → β < 4/3 → Six.BoundedPartials K →
            Six.SpatialEstimates F f c K T β ∧ Six.SpatialProduct F f c K T β ∧
            Six.EntireModel F f c K T β) ∧
        ∀ β : ℝ, 1 < β → β < 4/3 →
          (∀ R, Six.StripBounds R d β ∧
            ∀ n, Six.StripBounds R (Six.renorm (κ n) (Z n)) β) ∧
          Six.StripConvergence (fun n => Six.renorm (κ n) (Z n)) d β ∧
          ∀ γ η, β < γ → γ < 4-2*β → 0 < η → η < 2-β →
            Six.LiftedExplosion d x C g a u U T β γ η := by
  obtain ⟨F,f,c,T,g,h⟩ := exists_classical_blowup
  have hξ : ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, 0 < B ∧
      Negative.Tested (fun _ => noiseDistribution f T) (-1-ε) B := by
    intro ε hε
    obtain ⟨C,hC,hb⟩ := h.data.distributions_regularity hε
    exact ⟨C,hC,fun φ hφ δ hδ hd z => (hb T φ hφ δ hδ hd z.1 z.2).1⟩
  obtain ⟨φ,hφ,hs,hfail⟩ := h.data.noise_not_order_neg_one
  obtain ⟨D,hD,hB⟩ := h.data.noise_orderTwo T
  refine ⟨T,g,profile f T 0,noiseDistribution f T,profile f T,noise f T,counterterm c T,
    h.time_pos,h.smooth,h.bounded,h.smooth_initial,h.periodic 0,rfl,
    fun ψ => (h.data.distributions_periodic T ψ).1,hξ,h.data.spatial_driver T,
    ⟨φ,hφ,hs,hfail T⟩,h.remainder,h.explosion,
    ⟨D,hD,hB,h.data.no_orderTwo_endpoint hD⟩,h.periodic,
    fun t ht y => ⟨h.cancellation t ht y,h.equation t ht y⟩,?_⟩
  intro K hK
  let d := Negative.adjustedLimit F f c K T
  obtain ⟨ζ,κ,Z,hZ,hκ,hclose⟩ := Six.Osc.diagonal h.data hK T
  choose v hv using fun n => (hZ n).global_equation (κ n) h.smooth h.bounded
    h.smooth_initial.continuous (h.periodic 0)
  have hw := Six.smooth_window_global h.data hK T
  have hgrowth : ∀ M : ℝ, ∀ᶠ n in atTop, ∃ t x, M < |ζ n t x| := by
    have hf : FailsEndpoint d.noise T := ⟨φ,hφ,hs,hfail T⟩
    exact hf.driver_growth hZ (Six.strip_convergence (β := 5/4) (by norm_num)
      (fun n => (hZ n).potential.continuous) hw.continuous
      (hclose _ (by norm_num) (by norm_num)))
  refine ⟨d,ζ,κ,Z,v,Six.lift d.Q g (profile f T),rfl,Six.admissible_global h.data hK T,
    Six.periodic_global h.data hK T,Six.causal_integration h.data hK T,
    Six.singular_integration h.data hK T,hw,rfl,hZ,hκ,
    fun n => ⟨(hZ n).model_identities _,(hZ n).periodic_model _⟩,hgrowth,hv,
    fun n => (hZ n).columns (κ n),fun hk => ⟨Six.tempered_limit h.data hK hk T,
      fun n => (hZ n).tempered hk (κ n)⟩,?_,⟨_,_,Six.stabilising h hK⟩,
    ⟨F,f,c,h,rfl,rfl,rfl,rfl,fun _ hb hb' hk =>
      ⟨Six.spatial_estimates h.data hK hk T hb hb', Six.spatial_product h.data hK hk T hb hb',
        Six.entire_model h.data hK hk T hb hb'⟩⟩,?_⟩
  · intro χ hχ he
    subst K
    exact Six.Integration.actual_integrals h.data hχ T
  intro β hb hb'
  refine ⟨fun R => ⟨Six.strip_bounds_limit h.data hK T R hb hb',
      fun n => (hZ n).strip_bounds (κ n) R hb hb'⟩,
    Six.strip_convergence (by linarith) (fun n => (hZ n).potential.continuous)
      hw.continuous (hclose β hb hb'),?_⟩
  intro γ η hg hg' he he'
  exact Six.lifted_explosion h hK ⟨hb,hb',hg,by linarith,he,he'⟩

/-- Instantiate the actual moment-cancelling decomposition through degree
three and expose the smooth PDEs for the very same sequence as in the
closure conclusion. No kernel assumptions remain. -/
theorem exists_gpam_blowup_localised :
    ∃ (χ : Moment.Plane → ℝ) (T : ℝ) (g : ℂ → ℂ) (a : ℝ → ℂ) (u : Six.State)
      (d : Negative.Data) (ζ : ℕ → Negative.Field) (κ : ℕ → ℝ)
      (Z : ℕ → Negative.Data) (v : ℕ → Six.State) (U : Six.Jet)
      (x C : Negative.Field),
      let K := Moment.periodize (Moment.remainder χ)
      let G := Moment.periodize (Moment.localKernel χ)
      Moment.Cutoff χ ∧ Moment.periodize Moment.heat.uncurry = G + K ∧
      (∀ m n, 2*m+n ≤ 3 → Moment.moment χ m n = 0) ∧
      Six.Remainder K ∧ Six.BoundedPartials K ∧
      0 < T ∧ ContDiff ℝ ∞ g ∧
      (∀ j : ℕ, ∃ B : ℝ, ∀ z, ‖iteratedFDeriv ℝ j g z‖ ≤ B) ∧
      ContDiff ℝ ∞ a ∧ Function.Periodic a (2*π) ∧ u 0 = a ∧
      (∀ ε : ℝ, 0 < ε → ∃ B : ℝ, 0 < B ∧ Negative.Tested (fun _ => d.noise) (-1-ε) B) ∧
      SpatialDriver d.noise x T ∧ FailsEndpoint d.noise T ∧
      (∃ B : ℝ, ∀ t ∈ Ico 0 T, ∀ y, ‖u t y - Real.exp ((T-t)⁻¹) • direction y‖ ≤ B) ∧
      (∀ M : ℝ, ∀ᶠ t in 𝓝[<] T, ∀ y, M < ‖u t y‖) ∧
      Six.Admissible d K T ∧ Six.SingularIntegration d G T ∧
      Six.SmoothWindow d x C T ∧
      Six.Integration.RealisesIntegrals (Moment.localKernel χ) d.Q x C T ∧
      Six.TemperedModel d ∧ Six.PeriodicModel d ∧ U.u = u ∧ Tendsto κ atTop atTop ∧
      (∀ M : ℝ, ∀ᶠ n in atTop, ∃ t x, M < |ζ n t x|) ∧
      (∀ n, Six.CanonicalLift K (ζ n) (Z n) ∧ Six.TemperedModel (Six.renorm (κ n) (Z n)) ∧
        GlobalEquation (ζ n) (fun _ _ => κ n) g a (v n) ∧
        v n 0 = a ∧ (∃ B L, ReactionBounds (smoothReaction (ζ n) (fun _ _ => κ n) g) B L) ∧
        ∀ S : ℝ, Mild (v n) S a (fun t x =>
          ζ n t x • g (v n t x) - κ n • (fderiv ℝ g (v n t x) (g (v n t x))))) ∧
      ∀ β : ℝ, 1 < β → β < 4/3 →
        (∀ R, Six.StripBounds R d β ∧
          ∀ n, Six.StripBounds R (Six.renorm (κ n) (Z n)) β) ∧
        Six.StripConvergence (fun n => Six.renorm (κ n) (Z n)) d β ∧
        ∀ γ η, β < γ → γ < 4-2*β → 0 < η → η < 2-β →
          Six.LiftedExplosion d x C g a u U T β γ η ∧
          Six.MaximalAt d g a β γ η T U ∧ Six.TestedReconstruction u (U.expand d.Q) γ T ∧
          Six.Integration.TaylorProjection U (Six.force g U)
            (Six.Integration.primitives (Moment.localKernel χ) d.Q x C)
            (Six.duhamel a ((Six.force g U).diagonal x C)) T := by
  obtain ⟨χ,hχ,he,hK,hb,hm⟩ := Moment.periodic_decomposition 3
  obtain ⟨T,g,a,ξ,u,x,C,ht,hg,hd,ha,hp,h₀,_,hξ,hsp,hf,hr,hu,_,_,_,hk⟩ :=
    GPAM.exists_gpam_blowup_global
  obtain ⟨d,ζ,κ,Z,v,U,hξ',had,hper,_,hi,hw,hU,hZ,hκ,_,hgrowth,hv,_,htem,hint,_,_,hs⟩ := hk _ hK
  rw [he,add_sub_cancel_right] at hi
  exact ⟨χ,T,g,a,u,d,ζ,κ,Z,v,U,x,C,hχ,he,fun m n h => (hm m n h).2.1,hK,hb,
    ht,hg,hd,ha,hp,h₀,by rw [hξ']; exact hξ,by rw [hξ']; exact hsp,by rw [hξ']; exact hf,
    hr,hu,had,hi,hw,hint χ hχ rfl,(htem hb).1,hper,hU,hκ,hgrowth,
    fun n => ⟨hZ n,(htem hb).2 n,hv n,(hv n).initial,(hv n).estimates,(hv n).mild⟩,
    fun β hlo hhi => ⟨(hs β hlo hhi).1,(hs β hlo hhi).2.1,fun γ η h₁ h₂ h₃ h₄ =>
      let H := (hs β hlo hhi).2.2 γ η h₁ h₂ h₃ h₄
      ⟨H,H.maximal,H.tested,(hint χ hχ rfl).project H⟩⟩⟩

/-- One planar state coefficient, one scalar driver, and the same
approximations at every grading. The three negative symbols use the
auxiliary parameter p. The power family, including arbitrary polynomial
factors at the root, has estimates directly at β. The zero remainder gives
the full periodic heat potential by `adjustedPotential_zero`. -/
theorem exists_blowup_with_convergent_data :
    ∃ F f c T g, ClassicalBlowup F f c T g ∧
      Mild (profile f T) T (profile f T 0)
        (reaction (noise f T) (counterterm c T) g (profile f T)) ∧
      (∀ v : ℝ → ℝ → ℂ, ∀ x : ℝ,
        (∀ S ∈ Ioo 0 T, Mild v S (profile f T 0)
          (reaction (noise f T) (counterterm c T) g v)) →
        ¬ ContinuousWithinAt (fun t => v t x) (Iio T) T) ∧
      (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ Negative.Tested
        (fun _ => noiseDistribution f T) (-1-ε) C) ∧
      FailsEndpoint (noiseDistribution f T) T ∧
      (∀ φ : PlaneTest, tsupport φ ⊆ {p | p.1 < T} →
        noiseDistribution f T φ = ∫ t, ∫ x, noise f T t x * φ (t,x)) ∧
      ∀ β : ℝ, 1 < β → β < 2 → ∃ p : ℝ, Irrational p ∧ 1 < p ∧ p < min β (4/3) ∧
        Negative.Convergence F f c T p ∧
        ∀ K, BandKernel K → PowerSector F f c K T β ∧
          Negative.ConvergesTo (Negative.adjustedTruncation F f c K T)
            (Negative.adjustedLimit F f c K T) p := by
  obtain ⟨F,f,c,T,g,h,hξ,hp⟩ := exists_single_driver_example
  obtain ⟨φ,hφ,hs,hfail⟩ := h.data.noise_not_order_neg_one
  refine ⟨F,f,c,T,g,h,h.mild,(fun _ x hv => h.no_mild_extension x hv),hξ,⟨φ,hφ,hs,hfail T⟩,
    fun ψ hψ => (h.data.distributions_before ψ hψ).1, ?_⟩
  intro β hβ hβ'
  obtain ⟨p,hpi,hl,hr,hc,_⟩ := hp β hβ hβ'
  exact ⟨p,hpi,hl,hr,hc,fun _ hK =>
    ⟨h.data.power_sector hK T hβ hβ',
      Negative.adjusted_convergence h.data hK T hl (lt_min_iff.mp hr).2⟩⟩

end GPAM
