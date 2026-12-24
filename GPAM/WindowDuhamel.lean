module

public import GPAM.Projected
import all GPAM.Duhamel
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Duhamel's formula on a closed window

Spatial differentiation stays within the cylinder even at a time
endpoint. In the interior the equation itself controls the time
derivative. No extension of the solution to a smooth past is needed.
-/

public section
noncomputable section

open Set Real Filter Topology MeasureTheory
open scoped ContDiff
namespace GPAM.Six
open Negative

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} {u : ℝ → ℝ → E}

/-- Spatial smoothness, including the two time boundaries. -/
theorem closed_space (hT : 0 < T)
    (hu : ContDiffOn ℝ ∞ u.uncurry {p | p.1 ∈ Icc 0 T}) :
    ContDiffOn ℝ ∞ (fun p : Point => deriv (u p.1) p.2) {p | p.1 ∈ Icc 0 T} := by
  let D := {p : Point | p.1 ∈ Icc 0 T}
  have hd : UniqueDiffOn ℝ D := by
    rw [show D = Icc 0 T ×ˢ (univ : Set ℝ) by ext; simp [D]]
    exact (uniqueDiffOn_Icc hT).prod (uniqueDiffOn_univ (𝕜 := ℝ) (E := ℝ))
  have hs : ContDiffOn ℝ ∞ (fderivWithin ℝ u.uncurry D) D :=
    hu.fderivWithin hd (by simp)
  refine (hs.clm_apply (contDiffOn_const (c := (0,1)))).congr ?_
  intro p hp
  have hh := (hu.differentiableOn (by simp) p hp).hasFDerivWithinAt
  exact (hh.comp_hasDerivAt (f := fun x => (p.1,x)) p.2 ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2))
    (Eventually.of_forall fun _ => hp)).deriv

variable {v f : State}

/-- Duhamel's formula includes the terminal time. The PDE is only
needed in the interior, where the ambient time derivative is defined. -/
theorem closed_duhamel (hT : 0 < T)
    (hu : ContDiffOn ℝ ∞ v.uncurry {p | p.1 ∈ Icc 0 T})
    (hp : ∀ t ∈ Icc 0 T, Function.Periodic (v t) (2*π))
    (hf : ContinuousOn f.uncurry {p | p.1 ∈ Icc 0 T})
    (hpf : ∀ t ∈ Icc 0 T, Function.Periodic (f t) (2*π))
    (he : ∀ t ∈ Ioo 0 T, ∀ x, heat v t x = f t x) :
    ∀ b ∈ Icc 0 T, v b = duhamel (v 0) f b := by
  let vx (s : ℝ) := deriv (v s)
  let vxx (s : ℝ) := deriv (vx s)
  have hx : ContDiffOn ℝ ∞ vx.uncurry {p | p.1 ∈ Icc 0 T} := closed_space hT hu
  have hxx : ContDiffOn ℝ ∞ vxx.uncurry {p | p.1 ∈ Icc 0 T} := closed_space hT hx
  have hpx (t : ℝ) (ht : t ∈ Icc 0 T) := deriv_periodic (hp t ht)
  have hpxx (t : ℝ) (ht : t ∈ Icc 0 T) := deriv_periodic (hpx t ht)
  let vt := f + vxx
  have hc : ContinuousOn vt.uncurry {p | p.1 ∈ Icc 0 T} := hf.add hxx.continuousOn
  have hpt (t : ℝ) (ht : t ∈ Icc 0 T) : Function.Periodic (vt t) (2*π) :=
    (hpf t ht).add (hpxx t ht)
  have hte (s : ℝ) (hs : s ∈ Ioo 0 T) (x : ℝ) :
      deriv (fun r => v r x) s = vt s x := sub_eq_iff_eq_add.mp (he s hs x)
  obtain ⟨A,hA,h₀⟩ := cylinder_bound hu.continuousOn hp
  obtain ⟨B,hB,h₁⟩ := cylinder_bound hc hpt
  obtain ⟨C,hC,h₂⟩ := cylinder_bound hx.continuousOn hpx
  obtain ⟨E,hE,h₄⟩ := cylinder_bound hxx.continuousOn hpxx
  let D := A+B+C
  intro b hb
  funext x
  have hi : {p : Point | p.1 ∈ Icc 0 b} ⊆ {p | p.1 ∈ Icc 0 T} :=
    fun _ hz => Icc_subset_Icc_right hb.2 hz
  have hj : Ioo 0 b ⊆ Ioo 0 T := Ioo_subset_Ioo_right hb.2
  have hk : ∀ t ∈ Ioo 0 b, t ∈ Icc 0 T := fun _ ht => Ioo_subset_Icc_self (hj ht)
  have ha (t : ℝ) (ht : t ∈ Ioo 0 b) (y : ℝ) : ContDiffAt ℝ 2 v.uncurry (t,y) :=
    (hu.contDiffAt (continuous_fst.continuousAt.preimage_mem_nhds
      (Icc_mem_nhds ht.1 (ht.2.trans_le hb.2)))).of_le (by simp)
  have hm := heatAverage_continuous (hf.mono hi)
    (fun s hs => hpf s (Icc_subset_Icc_right hb.2 hs)) x
  have hd (s : ℝ) (hs : s ∈ Ioo 0 b) :
      HasDerivAt (fun r => heatAverage (b-r) (v r) x) (heatAverage (b-s) (f s) x) s := by
    have hu₂ : ContDiff ℝ 2 (v s) := (hu.comp_contDiff
      (contDiff_const.prodMk contDiff_id) (fun _ => hk _ hs)).of_le (by simp)
    have h₃ : ∀ y, ‖deriv (v s) y‖ ≤ C+E :=
      fun y => (h₂ s (hk s hs) y).trans (le_add_of_nonneg_right hE)
    have h₅ : ∀ y, ‖deriv (deriv (v s)) y‖ ≤ C+E :=
      fun y => (h₄ s (hk s hs) y).trans (le_add_of_nonneg_left hC)
    have ha₁ (t : ℝ) (ht : t ∈ Ioo 0 b) (y : ℝ) : ‖deriv (fun r => v r y) t‖ ≤ D := by
      rw [hte t (hj ht)]
      exact (h₁ t (hk t ht) y).trans (by unfold D; linarith)
    have h' := heatAverage_deriv hs ha ha₁
      (fun t ht y => (h₂ t (hk t ht) y).trans (by unfold D; linarith))
      (fun y => (h₀ s (hk s hs) y).trans (by unfold D; linarith)) x
    have hd₁ := heatAverage_integrable
      (hc.comp_continuous (continuous_const.prodMk continuous_id) (fun _ => hk _ hs))
      (hpt s (hk s hs)) (b-s) x
    have hd₂ := heatAverage_integrable
      (hxx.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
        (fun _ => hk _ hs)) (hpxx s (hk s hs)) (b-s) x
    simp only [Function.comp_def, Function.uncurry, id_eq] at hd₁ hd₂
    apply h'.congr_deriv
    unfold heatAverage
    have hsource : f s = fun y => vt s y - vxx s y := by
      funext y
      simp only [vt, Pi.add_apply, add_sub_cancel_right]
    rw [hsource]
    simp only [hte s (hj hs), smul_sub]
    rw [integral_sub hd₁ (density_spatial_integrable (h := b-s) hu₂ h₃ x),
      integral_sub hd₁ hd₂, density_parts (sub_pos.mpr hs.2) hu₂ h₃ h₅]
    rfl
  have hi' := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hb.1
    (heatAverage_continuous (hu.continuousOn.mono hi)
      (fun s hs => hp s (Icc_subset_Icc_right hb.2 hs)) x)
    hd (hm.intervalIntegrable_of_Icc hb.1)
  rw [duhamel,hi',sub_self,heatAverage_zero,sub_zero,add_sub_cancel]

end GPAM.Six
