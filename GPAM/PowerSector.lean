module

public import GPAM.PolynomialColumn
public import GPAM.PowerTransport

/-!
# Products of integrated bare noises with the driver

We consider X₀^r X^l (IΞ)^k Ξ. Identify their
homogeneities with the degrees in the forest grammar. Different triples
may have equal degrees, including zero.
-/

@[expose] public section
noncomputable section

open Real Filter
namespace GPAM
open Reconstruction Symbols

def powerSymbol (r l k : ℕ) : Symbol :=
  .noise (Forest.time^r * Forest.space^l * (Forest.integrate 1)^k)

theorem powerSymbol_degree (β : ℝ) (r l k : ℕ) :
    (powerSymbol r l k).degree β = 2 * (r:ℝ) + l + powerDegree β k := by
  simp [powerSymbol, powerDegree]
  ring

def decorated (F f c : ℝ → ℝ) (K : ℝ → ℝ → ℝ) (T : ℝ) (r l k n : ℕ) : Germ :=
  fun s y t x => (t-s)^r * (x-y)^l * powerApprox F f c K T k n s y t x

/-- Distributional convergence and centered testing estimates for all
the decorated columns. The transport estimates concern pure powers. -/
structure PowerSector (F f c : ℝ → ℝ) (K : ℝ → ℝ → ℝ) (T β : ℝ) : Prop where
  columns : ∀ r l k, ColumnConverges (decorated F f c K T r l k)
    ((powerSymbol r l k).degree β)
  consistent : ∀ k s y u v,
    columnLimit (powerApprox F f c K T k) s y - columnLimit (powerApprox F f c K T k) u v =
      ∑ i ∈ Finset.range k, powerCoeff (Negative.adjustedLimit F f c K T).Q k i u v s y •
        columnLimit (powerApprox F f c K T i) u v
  transport : ∀ k, ∃ A : ℝ, 0 ≤ A ∧ CoefficientBound (Finset.range k) (powerDegree β)
    (powerCoeff (Negative.adjustedLimit F f c K T).Q k) (powerDegree β k) A
  transport_error : ∀ k, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
    CoefficientBound (Finset.range k) (powerDegree β)
      (powerCoeff (adjustedPotential F f K n T) k -
        powerCoeff (Negative.adjustedLimit F f c K T).Q k) (powerDegree β k) ε

/-- The convergence is simultaneous over all triples below any cutoff. -/
theorem PowerSector.uniform_cutoff {F f c : ℝ → ℝ} {K : ℝ → ℝ → ℝ} {T β : ℝ}
    (h : PowerSector F f c K T β) (hβ : 1 < β) (hβ' : β < 2)
    (D : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ r l k, (powerSymbol r l k).degree β ≤ D →
      Negative.Tested (fun z => inducedDistribution (decorated F f c K T r l k n z.1 z.2) -
        columnLimit (decorated F f c K T r l k) z.1 z.2) ((powerSymbol r l k).degree β) ε ∧
      CoefficientBound (Finset.range k) (powerDegree β)
        (powerCoeff (adjustedPotential F f K n T) k -
          powerCoeff (Negative.adjustedLimit F f c K T).Q k) (powerDegree β k) ε := by
  obtain ⟨M,hM⟩ := exists_nat_gt ((D + β) / (2 - β))
  rw [div_lt_iff₀ (by linarith : 0 < 2 - β)] at hM
  have ht : ∀ᶠ n in atTop, ∀ r ∈ Finset.range M, ∀ l ∈ Finset.range M, ∀ k ∈ Finset.range M,
      Negative.Tested (fun z => inducedDistribution (decorated F f c K T r l k n z.1 z.2) -
        columnLimit (decorated F f c K T r l k) z.1 z.2) ((powerSymbol r l k).degree β) ε ∧
      CoefficientBound (Finset.range k) (powerDegree β)
        (powerCoeff (adjustedPotential F f K n T) k -
          powerCoeff (Negative.adjustedLimit F f c K T).Q k) (powerDegree β k) ε := by
    refine (Finset.eventually_all _).mpr fun r _ =>
      (Finset.eventually_all _).mpr fun l _ =>
        (Finset.eventually_all _).mpr fun k _ => ?_
    exact ((h.columns r l k).testing_error hε).and (h.transport_error k ε hε)
  filter_upwards [ht] with n hn r l k hd
  rw [powerSymbol_degree, powerDegree] at hd
  have hsum : ((r+l+k:ℕ):ℝ) * (2-β) < (M:ℝ) * (2-β) := by
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg (r+l) : (0:ℝ) ≤ ↑(r+l)) (sub_nonneg.mpr hβ.le)]
  have hs : r + l + k < M := by
    exact_mod_cast (mul_lt_mul_iff_left₀ (by linarith : 0 < 2 - β)).mp hsum
  exact hn r (Finset.mem_range.mpr (by omega)) l (Finset.mem_range.mpr (by omega))
    k (Finset.mem_range.mpr (by omega))

/-- Exactly the two prescribed values can survive on the diagonal. -/
theorem decorated_diagonal (F f c : ℝ → ℝ) (K : ℝ → ℝ → ℝ) (T : ℝ)
    (r l k n : ℕ) (s y : ℝ) :
    decorated F f c K T r l k n s y s y =
      if r = 0 ∧ l = 0 ∧ k = 0 then truncNoise f n T s y
      else if r = 0 ∧ l = 0 ∧ k = 1 then -truncCounterterm c n T s y else 0 := by
  by_cases hr : r = 0
  · subst r
    by_cases hl : l = 0
    · subst l
      rcases k with _ | k
      · simp [decorated, powerApprox, powerField_zero]
      rcases k with _ | k
      · simp [decorated, powerApprox, powerField_one, secondLevel]
      simp [decorated, powerApprox, powerField_diagonal _ _ _ _ _
        (show 2 ≤ k + 1 + 1 by omega)]
    · simp [decorated, hl]
  · simp [decorated, hr]

theorem RealBump.power_sector {F f c : ℝ → ℝ} {K : ℝ → ℝ → ℝ} {β : ℝ}
    (h : RealBump F f c) (hK : BandKernel K) (T : ℝ) (hβ : 1 < β) (hβ' : β < 2) :
    PowerSector F f c K T β := by
  refine ⟨?_, h.power_consistency hK T, fun k => (h.power_transport hK T hβ hβ' k).1,
    fun k => (h.power_transport hK T hβ hβ' k).2⟩
  intro r l k
  rw [powerSymbol_degree]
  exact (h.power_convergence hK T hβ hβ' k).polynomial r l

end GPAM
