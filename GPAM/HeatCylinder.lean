module

public import GPAM.Gaussian
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# Derivative bounds for Duhamel's formula

Spatial periodicity and joint smoothness on the open past suffice for
uniform estimates on every smaller closed time interval.
-/

@[expose] public section
noncomputable section

open Set Real Filter Topology
open scoped ContDiff

namespace GPAM.Cylinder

def dx (u : ℝ → ℝ → ℂ) (t : ℝ) : ℝ → ℂ := deriv (u t)
def dt (u : ℝ → ℝ → ℂ) (t x : ℝ) : ℂ := deriv (fun s => u s x) t

variable {u : ℝ → ℝ → ℂ} {T b : ℝ}

theorem space_smooth (h : ContDiffOn ℝ ∞ u.uncurry {p | p.1 < T}) :
    ContDiffOn ℝ ∞ (dx u).uncurry {p | p.1 < T} := by
  have ho : IsOpen {p : ℝ × ℝ | p.1 < T} := isOpen_lt continuous_fst continuous_const
  have he (z : ℝ × ℝ) (hz : z.1 < T) :
      (dx u).uncurry z = fderiv ℝ u.uncurry z (0,1) := by
    have hu := (h.contDiffAt (ho.mem_nhds hz)).differentiableAt (by simp)
    exact (hu.hasFDerivAt.comp_hasDerivAt z.2
      ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id' z.2))).deriv
  intro z hz
  have hc : ContDiffAt ℝ ∞ (fderiv ℝ u.uncurry) z :=
    (h.contDiffAt (ho.mem_nhds hz)).fderiv_right (by simp)
  have he' : (dx u).uncurry =ᶠ[𝓝 z] fun q => fderiv ℝ u.uncurry q (0,1) :=
    Filter.Eventually.mono (ho.mem_nhds hz) (fun q hq => he q hq)
  exact ((hc.clm_apply contDiffAt_const).congr_of_eventuallyEq he').contDiffWithinAt

theorem time_continuous (h : ContDiffOn ℝ ∞ u.uncurry {p | p.1 < T}) :
    ContinuousOn (dt u).uncurry {p | p.1 < T} := by
  have ho : IsOpen {p : ℝ × ℝ | p.1 < T} := isOpen_lt continuous_fst continuous_const
  refine ContinuousOn.congr (f := fun z => fderiv ℝ u.uncurry z (1,0)) ?_ ?_
  · intro z hz
    have hc : ContDiffAt ℝ ∞ (fderiv ℝ u.uncurry) z :=
      (h.contDiffAt (ho.mem_nhds hz)).fderiv_right (by simp)
    exact (hc.clm_apply contDiffAt_const).continuousAt.continuousWithinAt
  · intro z hz
    have hu := (h.contDiffAt (ho.mem_nhds hz)).differentiableAt (by simp)
    exact (hu.hasFDerivAt.comp_hasDerivAt z.1
      ((hasDerivAt_id' z.1).prodMk (hasDerivAt_const z.1 z.2))).deriv

theorem space_periodic (hp : ∀ t, Function.Periodic (u t) (2 * π)) (t : ℝ) :
    Function.Periodic (dx u t) (2 * π) := by
  intro x
  rw [dx, ← deriv_comp_add_const, show (fun x => u t (x + 2 * π)) = u t from funext (hp t)]

theorem time_periodic (hp : ∀ t, Function.Periodic (u t) (2 * π)) (t : ℝ) :
    Function.Periodic (dt u t) (2 * π) := by
  intro x
  simp only [dt, hp _ x]

theorem bound (h : ContinuousOn u.uncurry {p | p.1 < T})
    (hp : ∀ t, Function.Periodic (u t) (2 * π)) (hb : b < T) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s ∈ Icc 0 b, ∀ x, ‖u s x‖ ≤ B :=
  cylinder_bound (h.mono fun _ hx => hx.2.trans_lt hb) (fun s _ => hp s)

theorem estimates (h : ContDiffOn ℝ ∞ u.uncurry {p | p.1 < T})
    (hp : ∀ t, Function.Periodic (u t) (2 * π)) (hb : b < T) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s ∈ Icc 0 b, ∀ x, ‖u s x‖ ≤ B ∧ ‖dt u s x‖ ≤ B ∧
      ‖dx u s x‖ ≤ B ∧ ‖dx (dx u) s x‖ ≤ B := by
  obtain ⟨A,hA,h₀⟩ := bound h.continuousOn hp hb
  obtain ⟨B,hB,h₁⟩ := bound (time_continuous h) (time_periodic hp) hb
  obtain ⟨C,hC,h₂⟩ := bound (space_smooth h).continuousOn (space_periodic hp) hb
  obtain ⟨D,hD,h₃⟩ := bound (space_smooth (space_smooth h)).continuousOn
    (space_periodic (space_periodic hp)) hb
  refine ⟨A+B+C+D,by positivity,fun s hs x => ?_⟩
  exact ⟨(h₀ s hs x).trans (by linarith), (h₁ s hs x).trans (by linarith),
    (h₂ s hs x).trans (by linarith),(h₃ s hs x).trans (by linarith)⟩

end GPAM.Cylinder
