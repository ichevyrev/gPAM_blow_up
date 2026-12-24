module

public import GPAM.DensityPair
public import GPAM.WaveHeat
public import GPAM.WaveApproximation

/-! # Strip bounds pass to the limit -/

@[expose] public section
noncomputable section

open Real Filter Set Topology
namespace GPAM.Six
open Negative Osc

variable {ξ C K : Field} {κ R β ε : ℝ}

private theorem abs_split (a b : ℝ) : |a| ≤ |a-b| + |b| := by
  simpa only [sub_add_cancel] using abs_add_le (a-b) b

private theorem tested_limit {R a B : ℝ} {D d : Point → PlaneDistribution}
    (h : TestedOn R (fun z => D z - d z) a 1) (hb : TestedOn R D a B) :
    TestedOn R d a (B+1) := by
  intro φ hφ δ hδ hd z hz
  let ψ := φ.rescaled hφ hδ z.1 z.2
  rw [add_mul]
  have he := h φ hφ δ hδ hd z hz
  change |D z ψ - d z ψ| ≤ _ at he
  rw [abs_sub_comm] at he
  exact (abs_split (d z ψ) (D z ψ)).trans
    ((add_le_add he (hb φ hφ δ hδ hd z hz)).trans_eq (add_comm _ _))

theorem StripConvergence.limit_bounds {D : ℕ → Data} {d : Data}
    (hc : StripConvergence D d β) (hD : ∀ n, StripBounds R (D n) β) : StripBounds R d β := by
  constructor
  · intro i
    obtain ⟨n,hn⟩ := (hc.forcing R i 1 zero_lt_one).exists
    obtain ⟨B,hB,h⟩ := (hD n).forcing i
    exact ⟨B+1,by positivity,tested_limit hn h⟩
  · intro i
    obtain ⟨n,hn⟩ := (hc.solution R i 1 zero_lt_one).exists
    obtain ⟨B,hB,h⟩ := (hD n).solution i
    exact ⟨B+1,by positivity,tested_limit hn h⟩
  obtain ⟨n,hn⟩ := (hc.reexpansion R 1 zero_lt_one).exists
  obtain ⟨B,hB,h⟩ := (hD n).reexpansion
  refine ⟨B+1,by positivity,fun w z i hw hz => ?_⟩
  have he := hn w z i hw hz
  rw [abs_sub_comm] at he
  rw [add_mul,add_comm]
  exact (abs_split _ _).trans (add_le_add he (h w z i hw hz))

end GPAM.Six
