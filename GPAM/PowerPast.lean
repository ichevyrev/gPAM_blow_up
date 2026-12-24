module

public import GPAM.CommonPast
public import GPAM.PowerSector

/-!
# Exact identification of the power family in the smooth past

A single cutoff works for every polynomial decoration and every power
on a fixed earlier cylinder, with no restriction on the test scale.
-/

public section

open Set Filter Topology
namespace GPAM
open Reconstruction

theorem bandKernel_zero : BandKernel (fun _ _ => 0) :=
  ⟨contDiff_const, fun _ _ => rfl, 0, fun _ _ => rfl⟩

theorem adjustedPotential_zero (F f : ℝ → ℝ) (n : ℕ) (T : ℝ) :
    adjustedPotential F f (fun _ _ => 0) n T = heatPotential F n T := by
  funext t x
  simp [adjustedPotential, kernelConv]

variable {F f c : ℝ → ℝ} {K : ℝ → ℝ → ℝ} {T t : ℝ}

/-- The whole power family is eventually constant on tests and base points
in the common past, simultaneously over all indices. -/
theorem RealBump.decorated_past (h : RealBump F f c) (hK : BandKernel K)
    (hc : ∀ τ < 0, K τ = 0) (ht : t < T) :
    ∀ᶠ n in atTop, ∀ r l k, ∀ s ≤ t, ∀ y, ∀ φ : PlaneTest,
      tsupport φ ⊆ {p | p.1 ≤ t} →
        columnLimit (decorated F f c K T r l k) s y φ =
          inducedDistribution (decorated F f c K T r l k n s y) φ := by
  have he := (h.adjusted_limit_past hK hc ht).and (h.eventually_truncations_eq_past ht)
  filter_upwards [he] with n hn r l k s hs y φ hφ
  have hh := (h.power_sector hK T (β := 3/2) (by norm_num) (by norm_num)).columns r l k
  obtain ⟨_,_,hb⟩ := hh.bounded
  rw [inducedDistribution_apply ((hb n).continuous s y)]
  apply RealBump.identify_distribution (fun m => (hb m).continuous s y) (hh.distributions s y)
  filter_upwards [he] with m hm p hp
  have hd : p.1 ≤ t := hφ hp
  simp only [decorated, powerApprox, powerField, hn.1 s hs, hm.1 s hs, hn.1 p.1 hd,
    hm.1 p.1 hd, (hn.2 _ hd).1, (hm.2 _ hd).1, (hn.2 _ hd).2.2.1, (hm.2 _ hd).2.2.1]

end GPAM
