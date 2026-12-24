module

public import GPAM.Kernel

/-!
# Stability under subtraction of the smooth heat-kernel remainder

Integration by parts reduces the perturbation to a bounded operator on the
uniformly convergent spatial potentials. Consequently the estimates for the
second level and the parabolic Hölder convergence hold for the adjusted
potential on every compact target interval.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Real Set
open scoped ContDiff Topology

namespace GPAM

variable {F f c : ℝ → ℝ} {K : ℝ → ℝ → ℝ} {p ε : ℝ}

theorem DerivativeBound.add {u v : ℝ → ℝ → ℝ} {A B : ℝ}
    (hu : DerivativeBound u A) (hv : DerivativeBound v B) : DerivativeBound (u + v) (A + B) := by
  have he (t : ℝ) : deriv ((u + v) t) = deriv (u t) + deriv (v t) :=
    funext fun x ↦ deriv_add ((hu.space t).differentiable (by norm_num) x)
      ((hv.space t).differentiable (by norm_num) x)
  refine ⟨hu.continuous.add hv.continuous, fun x ↦ (hu.time x).add (hv.time x),
    fun t ↦ (hu.space t).add (hv.space t), ?_, ?_, ?_⟩
  · intro t x
    simp only [Pi.add_apply, deriv_fun_add (hu.time x t) (hv.time x t)]
    exact (abs_add_le ..).trans (add_le_add (hu.dt t x) (hv.dt t x))
  · intro t x
    rw [he, Pi.add_apply]
    exact (abs_add_le ..).trans (add_le_add (hu.dx t x) (hv.dx t x))
  · intro t x
    rw [he, deriv_add ((hu.space t).differentiable_deriv_two x)
      ((hv.space t).differentiable_deriv_two x)]
    exact (abs_add_le ..).trans (add_le_add (hu.dxx t x) (hv.dxx t x))

/-- The potential for the singular kernel, given its smooth periodized remainder. -/
def adjustedPotential (F f : ℝ → ℝ) (K : ℝ → ℝ → ℝ) (N : ℕ) (T : ℝ) : ℝ → ℝ → ℝ :=
  heatPotential F N T - kernelConv K (truncNoise f N T) T

theorem adjustedPotential_periodic (hp : ∀ t, Function.Periodic (K t) (2 * π))
    (F f : ℝ → ℝ) (N : ℕ) (T t : ℝ) :
    Function.Periodic (adjustedPotential F f K N T t) (2 * π) := by
  intro x
  simp only [adjustedPotential, Pi.sub_apply, heatPotential_periodic F N T t x,
    kernelConv_periodic hp _ T t x]

namespace RealBump

variable (h : RealBump F f c)
include h

theorem adjustedPotential_eq (hK : BandKernel K) (N : ℕ) (T : ℝ) :
    adjustedPotential F f K N T - truncPotential F N T =
      Heat.remainder F N T + kernelConv (kernelDx (kernelDx K)) (truncPotential F N T) T := by
  rw [adjustedPotential, heatPotential, h.kernelConv_noise hK]
  abel

theorem kernelConv_potential_bounds (hK : BandKernel K) :
    ∃ B : ℝ, 0 < B ∧ ∀ T N,
      DerivativeBound (kernelConv K (truncPotential F N T) T) B ∧
        ∀ t x, |kernelConv K (truncPotential F N T) T t x| ≤ B := by
  obtain ⟨C, hC, hc⟩ := hK.conv_bounds
  obtain ⟨M, hM, hm⟩ := h.holder_truncPotential (p := 5 / 4) (by norm_num) (by norm_num)
  exact ⟨C * M, by positivity, fun T N ↦ hc hM (h.smooth_truncPotential N T).continuous
    (hm T N).bound T⟩

theorem kernelConv_potential_cauchy (hK : BandKernel K) (hε : 0 < ε) :
    ∃ J : ℕ, ∀ T, ∀ m ≥ J, ∀ n ≥ J,
      let d := kernelConv K (truncPotential F n T) T - kernelConv K (truncPotential F m T) T
      DerivativeBound d ε ∧ ∀ t x, |d t x| ≤ ε := by
  obtain ⟨C, hC, hc⟩ := hK.conv_bounds
  have he := div_pos hε hC
  obtain ⟨J, hj⟩ := h.holder_truncPotential_cauchy (p := 5 / 4) (by norm_num) (by norm_num) he
  refine ⟨J, fun T m hm n hn ↦ ?_⟩
  have hu := (h.smooth_truncPotential n T).continuous
  have hv := (h.smooth_truncPotential m T).continuous
  have hd : Continuous (truncPotential F n T - truncPotential F m T).uncurry := hu.sub hv
  have hb := hc he hd (hj T m hm n hn).bound T
  rwa [kernelConv_sub hK.smooth.continuous hu hv, mul_div_cancel₀ _ hC.ne'] at hb

theorem adjustedPotential_bounds (hK : BandKernel K) :
    ∃ B : ℝ, 0 < B ∧ ∀ T N, DerivativeBound (adjustedPotential F f K N T - truncPotential F N T) B ∧
      ∀ t x, |adjustedPotential F f K N T t x - truncPotential F N T t x| ≤ B := by
  obtain ⟨A, hA, ha⟩ := Heat.remainder_bounds h
  obtain ⟨B, hB, hb⟩ := h.kernelConv_potential_bounds hK.dx.dx
  refine ⟨A + B, by positivity, fun T N ↦ ?_⟩
  change DerivativeBound _ _ ∧ ∀ t x, |(adjustedPotential F f K N T - truncPotential F N T) t x| ≤ _
  rw [h.adjustedPotential_eq hK]
  exact ⟨(ha T N).1.add (hb T N).1, fun t x ↦
    (abs_add_le ..).trans (add_le_add ((ha T N).2 t x) ((hb T N).2 t x))⟩

theorem adjustedPotential_cauchy (hK : BandKernel K) (hε : 0 < ε) :
    ∃ J : ℕ, ∀ T, ∀ m ≥ J, ∀ n ≥ J,
      let d := (adjustedPotential F f K n T - truncPotential F n T) -
        (adjustedPotential F f K m T - truncPotential F m T)
      DerivativeBound d ε ∧ ∀ t x, |d t x| ≤ ε := by
  obtain ⟨I, hi⟩ := Heat.remainder_cauchy h (half_pos hε)
  obtain ⟨J, hj⟩ := h.kernelConv_potential_cauchy hK.dx.dx (half_pos hε)
  refine ⟨max I J, fun T m hm n hn ↦ ?_⟩
  obtain ⟨hmI, hmJ⟩ := max_le_iff.mp hm
  obtain ⟨hnI, hnJ⟩ := max_le_iff.mp hn
  obtain ⟨ha, ha'⟩ := hi T m hmI n hnI
  obtain ⟨hb, hb'⟩ := hj T m hmJ n hnJ
  dsimp only
  rw [h.adjustedPotential_eq hK, h.adjustedPotential_eq hK, add_sub_add_comm]
  have he : ε / 2 + ε / 2 = ε := by ring
  exact ⟨(ha.add hb).mono he.le, fun t x ↦
    (abs_add_le ..).trans ((add_le_add (ha' t x) (hb' t x)).trans_eq he)⟩

theorem adjusted_second_bound (hK : BandKernel K) (hp : 1 < p) (hp' : p < 4 / 3) :
    ∃ C : ℝ, 0 < C ∧ ∀ T N,
      CenteredBound (secondLevel f c N T (adjustedPotential F f K N T)) (2 - 2 * p) C := by
  obtain ⟨_, hB, hb⟩ := h.adjustedPotential_bounds hK
  obtain ⟨C, hC, hc⟩ := h.secondLevel_bounds hp hp' hB
  exact ⟨C, hC, fun T N ↦ hc T N _ (hb T N).1⟩

theorem adjusted_holder_limit (hK : BandKernel K) (T : ℝ) (hp : 1 < p) (hp' : p < 4 / 3)
    (hε : 0 < ε) :
    ∃ J : ℕ, ∀ n ≥ J, ParabolicHolder
      (adjustedPotential F f K n T - holderLimit (fun m ↦ adjustedPotential F f K m T))
      (2 - p) ε := by
  refine h.holder_Q_limit hp hp' (T := T) ?_ hε
  intro η hη
  obtain ⟨J, hj⟩ := h.adjustedPotential_cauchy hK hη
  exact ⟨J, hj T⟩

section Local

variable (hK : ContDiff ℝ ∞ K.uncurry) (hper : ∀ t, Function.Periodic (K t) (2 * π))
  (T : ℝ) {I : Set ℝ} (hI : IsCompact I)
include hK hper hI

end Local

end RealBump

end GPAM
