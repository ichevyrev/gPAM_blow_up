module

public import GPAM.ColumnIdentity
public import GPAM.PowerBase
public import GPAM.PowerCoefficients
public import GPAM.PowerTerminal

/-!
# All powers of one integrated noise times the driver

The auxiliary grading makes every column after the first two positive.
Induction constructs the distributions and proves convergence, including
the subtraction determined by the derivative of the binomial identity.
The same realizations work at the requested grading, even at degree zero.
-/

public section
noncomputable section

open Filter Real Topology

namespace GPAM
open Reconstruction

theorem CenteredBound.lower {G : Germ} {a b C : ℝ} (h : CenteredBound G a C)
    (hC : 0 ≤ C) (hb : b ≤ a) : CenteredBound G b C :=
  ⟨h.continuous,fun φ hφ δ hδ hd s y => (h.bound φ hφ δ hδ hd s y).trans
    (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_ge hδ hd hb) hC)⟩

theorem Reconstruction.ColumnConverges.lower {G : ℕ → Germ} {a b : ℝ}
    (h : ColumnConverges G a) (hb : b ≤ a) : ColumnConverges G b := by
  obtain ⟨C,hC,hb'⟩ := h.bounded
  refine ⟨⟨C,hC,fun n => (hb' n).lower hC hb⟩, ?_, h.distributions⟩
  intro ε hε
  obtain ⟨J,hJ⟩ := h.cauchy ε hε
  exact ⟨J,fun m hm n hn => (hJ m hm n hn).lower hε.le hb⟩

namespace RealBump

variable {F f c : ℝ → ℝ} {K : ℝ → ℝ → ℝ} {p β : ℝ}
    (h : RealBump F f c) (hK : BandKernel K)
include h hK

/-- All columns in this family converge in the auxiliary grading. -/
theorem power_aux (T : ℝ) (hp : 1 < p) (hp' : p < 4/3) (k : ℕ) :
    ColumnConverges (powerApprox F f c K T k) (powerDegree p k) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk : 2 ≤ k
    · let Q := fun n => adjustedPotential F f K n T
      obtain ⟨⟨B,hB,hQ⟩,hQC⟩ := h.adjusted_holder_bounds hK T hp hp'
      obtain ⟨ha,hc,hx,hxc⟩ := power_coefficients hB hQ hQC k
      have ha' : 0 < powerDegree p k := by
        have h₂ : (2:ℝ) ≤ k := by exact_mod_cast hk
        unfold powerDegree
        nlinarith
      have hb (i : ℕ) (hi : i ∈ Finset.range k) : powerDegree p i < powerDegree p k := by
        have hl : (i:ℝ) < k := by exact_mod_cast Finset.mem_range.mp hi
        unfold powerDegree
        nlinarith
      exact positive_column (H := fun n => powerField f c n T (Q n)) ha' hb
        (fun n => h.power_terminal hK T n k hk)
        (fun n => power_expansion f c n T (Q n) k)
        (fun i hi => ih i (Finset.mem_range.mp hi)) ha hc hx hxc
    rcases (show k = 0 ∨ k = 1 by omega) with rfl|rfl
    · exact h.power_zero K T hp hp'
    · exact h.power_one hK T hp hp'

/-- The basis change fixes IΞ, so lowering its degree only weakens
the required testing estimate for these columns. -/
theorem power_convergence (T : ℝ) (hβ : 1 < β) (_hβ' : β < 2) (k : ℕ) :
    ColumnConverges (powerApprox F f c K T k) (powerDegree β k) := by
  obtain ⟨q,hq,hq'⟩ := exists_between (lt_min hβ (by norm_num : (1:ℝ) < 4/3))
  obtain ⟨hl,hu⟩ := lt_min_iff.mp hq'
  apply (h.power_aux hK T hq hu k).lower
  unfold powerDegree
  exact sub_le_sub (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg k)) hl.le

/-- Consistency of distributional realizations at arbitrary base points. -/
theorem power_consistency (T : ℝ) (k : ℕ) (s y u v : ℝ) :
    columnLimit (powerApprox F f c K T k) s y - columnLimit (powerApprox F f c K T k) u v =
      ∑ i ∈ Finset.range k, powerCoeff (Negative.adjustedLimit F f c K T).Q k i u v s y •
        columnLimit (powerApprox F f c K T i) u v := by
  have hc := h.power_aux hK T (p := 5/4) (by norm_num) (by norm_num)
  refine (hc k).consistent
    (H := fun n => powerField f c n T (adjustedPotential F f K n T))
    (b := powerDegree (5/4)) (fun i _ => hc i)
    (fun n => power_expansion f c n T (adjustedPotential F f K n T) k) ?_ s y u v
  intro i _ t x r w
  exact (((Negative.adjusted_tendsto h hK T t x).sub
    (Negative.adjusted_tendsto h hK T r w)).pow (k-i)).const_mul (k.choose i : ℝ)

end RealBump
end GPAM
