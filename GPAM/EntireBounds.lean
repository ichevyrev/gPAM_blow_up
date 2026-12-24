module

public import GPAM.EntireKernel

/-!
# Parabolic consequences of Proposition 3.2 on the whole cylinder

Apply the global convolution bound to the smooth correction in the
decomposition Q = W + Y. This gives bounds and a Cauchy estimate on Y
uniformly in target time and in translations of the common source band.
-/

@[expose] public section
noncomputable section

open Real Set Filter Topology
namespace GPAM.Six
open Negative

variable {F f c : ℝ → ℝ} {K : Field} {β ε : ℝ}

theorem Remainder.correction (hK : Remainder K) (h : RealBump F f c) (n : ℕ) (T : ℝ) :
    adjustedPotential F f K n T - truncPotential F n T =
      Heat.remainder F n T + kernelConv (kernelDx (kernelDx K)) (truncPotential F n T) T := by
  rw [adjustedPotential, heatPotential, hK.conv_noise h]
  abel

theorem Remainder.correction_bounds (hK : Remainder K) (hk : BoundedPartials K)
    (h : RealBump F f c) :
    ∃ B : ℝ, 0 < B ∧ ∀ T n, DerivativeBound (adjustedPotential F f K n T - truncPotential F n T) B ∧
      ∀ t x, |adjustedPotential F f K n T t x - truncPotential F n T t x| ≤ B := by
  obtain ⟨A,hA,ha⟩ := Heat.remainder_bounds h
  obtain ⟨C,hC,hc⟩ := hK.dx.dx.conv_bounds hk.dx.dx
  obtain ⟨M,hM,hm⟩ := h.holder_truncPotential (p := 5/4) (by norm_num) (by norm_num)
  refine ⟨A + C*M, by positivity, fun T n => ?_⟩
  have hb := hc hM (h.smooth_truncPotential n T).continuous (hm T n).bound T
  change DerivativeBound _ _ ∧ ∀ t x, |(adjustedPotential F f K n T - truncPotential F n T) t x| ≤ _
  rw [hK.correction h]
  exact ⟨(ha T n).1.add hb.1, fun t x =>
    (abs_add_le ..).trans (add_le_add ((ha T n).2 t x) (hb.2 t x))⟩

theorem Remainder.correction_cauchy (hK : Remainder K) (hk : BoundedPartials K)
    (h : RealBump F f c) (he : 0 < ε) :
    ∃ J : ℕ, ∀ T, ∀ m ≥ J, ∀ n ≥ J,
      let d := (adjustedPotential F f K n T - truncPotential F n T) -
        (adjustedPotential F f K m T - truncPotential F m T)
      DerivativeBound d ε ∧ ∀ t x, |d t x| ≤ ε := by
  obtain ⟨I,hi⟩ := Heat.remainder_cauchy h (half_pos he)
  obtain ⟨C,hC,hc⟩ := hK.dx.dx.conv_bounds hk.dx.dx
  have hs := div_pos (half_pos he) hC
  obtain ⟨J,hj⟩ := h.holder_truncPotential_cauchy (p := 5/4) (by norm_num) (by norm_num) hs
  refine ⟨max I J, fun T m hm n hn => ?_⟩
  obtain ⟨hmI,hmJ⟩ := max_le_iff.mp hm
  obtain ⟨hnI,hnJ⟩ := max_le_iff.mp hn
  obtain ⟨ha,ha'⟩ := hi T m hmI n hnI
  have hu := (h.smooth_truncPotential n T).continuous
  have hv := (h.smooth_truncPotential m T).continuous
  have hd : Continuous (truncPotential F n T - truncPotential F m T).uncurry := hu.sub hv
  have hb := hc hs hd (hj T m hmJ n hnJ).bound T
  rw [kernelConv_sub hK.dx.dx.smooth.continuous hu hv, mul_div_cancel₀ _ hC.ne'] at hb
  dsimp only
  rw [hK.correction h, hK.correction h, add_sub_add_comm]
  exact ⟨(ha.add hb.1).mono (add_halves ε).le, fun t x =>
    (abs_add_le ..).trans ((add_le_add (ha' t x) (hb.2 t x)).trans_eq (add_halves ε))⟩

theorem Remainder.second_bound (hK : Remainder K) (hk : BoundedPartials K)
    (h : RealBump F f c) (hb : 1 < β) (hb' : β < 4/3) :
    ∃ C : ℝ, 0 < C ∧ ∀ T n,
      CenteredBound (secondLevel f c n T (adjustedPotential F f K n T)) (2-2*β) C := by
  obtain ⟨_,hB,hq⟩ := hK.correction_bounds hk h
  obtain ⟨C,hC,hc⟩ := h.secondLevel_bounds hb hb' hB
  exact ⟨C,hC,fun T n => hc T n _ (hq T n).1⟩

theorem Remainder.holder_limit (hK : Remainder K) (hk : BoundedPartials K)
    (h : RealBump F f c) (T : ℝ) (hb : 1 < β) (hb' : β < 4/3) (he : 0 < ε) :
    ∃ J : ℕ, ∀ n ≥ J, ParabolicHolder
      (adjustedPotential F f K n T - (adjustedLimit F f c K T).Q) (2-β) ε := by
  refine h.holder_Q_limit hb hb' (T := T) ?_ he
  intro η hη
  obtain ⟨J,hJ⟩ := hK.correction_cauchy hk h hη
  exact ⟨J,hJ T⟩

/-- Parabolic bounds following Proposition 3.2. Tests may be continuous in
time with only the two spatial derivatives specified in UnitTest. -/
structure GlobalBounds (F f c : ℝ → ℝ) (K : Field) (T β : ℝ) : Prop where
  driver : ∃ C : ℝ, 0 < C ∧ ∀ n, TestBound (truncNoise f n T) (-β) C
  product : ∃ C : ℝ, 0 < C ∧ ∀ n,
    CenteredBound (secondLevel f c n T (adjustedPotential F f K n T)) (2-2*β) C
  driver_error : ∀ ε : ℝ, 0 < ε → ∃ J : ℕ, ∀ n ≥ J, ∀ φ : Field, UnitTest φ →
    ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ s y : ℝ,
      |testPair (truncNoise f n T) φ δ s y - pairingLimit (fun m => truncNoise f m T) φ δ s y| ≤
        ε * δ ^ (-β)
  product_error : ∀ ε : ℝ, 0 < ε → ∃ J : ℕ, ∀ n ≥ J, ∀ φ : Field, UnitTest φ →
    ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ s y : ℝ,
      |testPair (secondLevel f c n T (adjustedPotential F f K n T) s y) φ δ s y -
        pairingLimit (fun m => secondLevel f c m T (adjustedPotential F f K m T) s y)
          φ δ s y| ≤ ε * δ ^ (2 - 2*β)
  potential_error : ∀ ε : ℝ, 0 < ε → ∃ J : ℕ, ∀ n ≥ J, ParabolicHolder
    (adjustedPotential F f K n T - (adjustedLimit F f c K T).Q) (2-β) ε

theorem global_bounds (h : RealBump F f c) (hK : Remainder K) (hk : BoundedPartials K)
    (T : ℝ) (hb : 1 < β) (hb' : β < 4/3) : GlobalBounds F f c K T β := by
  obtain ⟨A,hA,ha⟩ := h.truncation_bounds hb hb'
  obtain ⟨D,hD,hd⟩ := hK.second_bound hk h hb hb'
  refine ⟨⟨A,hA,fun n => (ha T n).1⟩,⟨D,hD,hd T⟩,?_,?_,
    fun _ => hK.holder_limit hk h T hb hb'⟩
  · intro ε he
    obtain ⟨J,hJ⟩ := h.truncation_limits hb hb' he
    exact ⟨J,fun n hn φ hφ δ hδ _ s y => (hJ T n hn φ hφ δ hδ s y).1⟩
  intro ε he
  obtain ⟨_,hB,hq⟩ := hK.correction_bounds hk h
  refine h.secondLevel_limits hb hb' hB (fun n => (hq T n).1) ?_ he
  intro η hη
  obtain ⟨J,hJ⟩ := hK.correction_cauchy hk h hη
  exact ⟨J, fun m hm n hn => (hJ T m hm n hn).1⟩

end GPAM.Six
