module

public import GPAM.PeriodicBounds
public import GPAM.EntireKernel

/-! Every time derivative of the smooth correction has a uniform spatial
Hölder bound. The time support restriction is on the source only. -/

public section
noncomputable section

open Real Filter Topology
open scoped ContDiff
namespace GPAM.Six
open Negative

variable {F f c : ℝ → ℝ} {K : Field} {β : ℝ}

theorem Remainder.spatial_kernel (hK : Remainder K) (hk : BoundedPartials K)
    (h : RealBump F f c) (T : ℝ) (hb : 1 < β) (hb' : β < 4/3) (k : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ParabolicHolder
      (mixed (List.replicate k Axis.time)
        (kernelConv (kernelDx (kernelDx K)) (spatialPotential F T) T)) (2-β) M := by
  let L := kernelDx (kernelDx K)
  let u := kernelConv L (spatialPotential F T) T
  let q := List.replicate k Axis.time
  obtain ⟨A,hA,ha⟩ := h.holder_truncPotential hb hb'
  have hu := h.continuous_spatialPotential T
  have hm (t x) : |spatialPotential F T t x| ≤ A :=
    le_of_tendsto (h.tendsto_truncPotential T t x).abs
      (.of_forall fun n => (ha T n).bound t x)
  have hc (r : List Axis) : ∃ B : ℝ, 0 < B ∧ ∀ t x, |mixed r u t x| ≤ B := by
    obtain ⟨D,hD,hd⟩ := hk.dx.dx r
    refine ⟨2 * π * (log 2)⁻¹ * D * A, by positivity, ?_⟩
    unfold u L
    rw [hK.dx.dx.conv_mixed hu]
    exact entire_conv_bound hd hm T
  obtain ⟨B,hB,hb₀⟩ := hc q
  obtain ⟨C,hC,hc₀⟩ := hc (.time :: q)
  obtain ⟨D,hD,hd₀⟩ := hc (.space :: q)
  have hs : ContDiff ℝ ∞ (mixed q u).uncurry :=
    (mixed_control (smooth_kernelConv hK.dx.dx.smooth hu T) q).1
  refine ⟨2 * (B+C+D), by positivity,
    ParabolicHolder.of_deriv (by linarith) (by linarith) (by positivity)
    (fun t x => (hb₀ t x).trans (by linarith)) ?_ ?_ (fun t x => (hc₀ t x).trans (by linarith))
    (fun t x => (hd₀ t x).trans (by linarith))⟩
  · intro x
    exact (hs.differentiable (by simp)).comp (differentiable_id.prodMk (differentiable_const x))
  · intro t
    exact (hs.differentiable (by simp)).comp ((differentiable_const t).prodMk differentiable_id)

end GPAM.Six
