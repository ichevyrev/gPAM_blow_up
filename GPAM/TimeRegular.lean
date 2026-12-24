module

public import GPAM.TimeRegularDrivers
public import GPAM.TimeRegularHeat
public import GPAM.SpatialKernel

/-!
# Remark 3.3 on smoothness in time

The target spaces use the sup norm on the normalized spatial tests
and on the values and scaled spatial differences, respectively. All
three curves are smooth on the entire real line.
-/

public section
noncomputable section

open Real
open scoped ContDiff

namespace GPAM.TimeRegular
open Negative Six

variable {F f c : ℝ → ℝ} {β : ℝ} {K : Field}

theorem adjusted_smooth (h : RealBump F f c) (hK : Remainder K) (hk : BoundedPartials K)
    (T : ℝ) (hb : 1 < β) (hb' : β < 4/3) :
    Smooth (observed (2-β) (adjustedLimit F f c K T).Q) := by
  let v := kernelConv (kernelDx (kernelDx K)) (spatialPotential F T) T
  have hc : ContDiff ℝ ∞ v.uncurry :=
    smooth_kernelConv hK.dx.dx.smooth (h.continuous_spatialPotential T) T
  have hv : Smooth (observed (2-β) v) := by
    refine smooth_sup (fun k => observed (2-β) (mixed (List.replicate k Axis.time) v)) ?_ ?_
    · intro k
      rw [List.replicate_succ, mixed]
      apply observed_deriv
      intro t x
      have hs := (mixed_control hc (List.replicate k Axis.time)).1
      have ht : Differentiable ℝ (fun s => mixed (List.replicate k Axis.time) v s x) :=
        (hs.differentiable (by simp)).comp (differentiable_id.prodMk (differentiable_const x))
      exact (ht t).hasDerivAt
    intro k
    obtain ⟨M,_,hm⟩ := hK.spatial_kernel hk h T hb hb' k
    exact ⟨M, observed_bound hm⟩
  have he (A B : Field) : observed (2-β) (A+B) = observed (2-β) A + observed (2-β) B := by
    funext t i
    rcases i with x | ⟨x,y⟩
    · rfl
    simp only [observed, Pi.add_apply, add_sub_add_comm, add_div]
  rw [adjustedLimit_eq_global h hK, he]
  exact (heat_smooth h T hb hb').add hv

/-- Remark 3.3, valid for any entire smooth remainder with bounded
partial derivatives of every order, including the zero remainder. -/
theorem time_regularity (h : RealBump F f c) (hK : Remainder K) (hk : BoundedPartials K)
    (T : ℝ) (hb : 1 < β) (hb' : β < 4/3) :
    Smooth (tested (-β) (noise f T)) ∧
    Smooth (tested (2-2*β) (spatialPotential F T * noise f T - counterterm c T)) ∧
    Smooth (observed (2-β) (adjustedLimit F f c K T).Q) :=
  ⟨noise_smooth h T hb hb', product_smooth h T hb hb', adjusted_smooth h hK hk T hb hb'⟩

end GPAM.TimeRegular
