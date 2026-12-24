module

public import GPAM.DensityGeneral

/-! The smooth model of §4.1 allows a bounded counterterm on the entire
time axis. Only the driver is required to have compact time support. -/

public section
noncomputable section
namespace GPAM.Six
open Negative Real

theorem pair_bounds {K ξ C : Field} {M β : ℝ} (hK : Remainder K) (hξ : BandKernel ξ)
    (hc : Continuous C.uncurry) (hm : ∀ t x, |C t x| ≤ M)
    (R : ℝ) (hb : 1 < β) (hb' : β < 4/3) : StripBounds R (pairModel K ξ C) β := by
  have H := (gaussian_lift hK hξ).strip_bounds 0 R hb hb'
  rw [renorm_zero] at H
  refine ⟨fun i => ?_, H.solution, H.reexpansion⟩
  obtain ⟨B,hB,h⟩ := H.forcing i
  have hM : 0 ≤ M := (abs_nonneg _).trans (hm 0 0)
  have he (z : Point) : realise (pairModel K ξ C) z (unit i) =
      realise (canonical ξ (smoothPotential K ξ)) z (unit i) -
        (unit i).2.2 • inducedDistribution C := by
    simp only [realise,pairModel,smoothPair,canonical,smul_sub]
    abel
  refine ⟨B+4*M,by positivity,fun φ hφ δ hd h₁ z hz => ?_⟩
  simp only [he,add_mul]
  have hbase := h φ hφ δ hd h₁ z hz
  cases i with
  | driver | space =>
    simp only [unit,zero_smul,sub_zero]
    exact hbase.trans (le_add_of_nonneg_right (by positivity))
  | product =>
    simp only [unit,one_smul,sub_apply]
    apply (abs_sub ..).trans (add_le_add hbase ?_)
    rw [PlaneTest.induced_rescaled hc]
    exact Osc.Small.of_bound (p:=2-2*β) (by linarith) hM hm _ hφ δ hd h₁ z.1 z.2

end GPAM.Six
