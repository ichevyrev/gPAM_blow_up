module

public import GPAM.WindowTests

/-! # Rescaled tests supported inside the closed time window -/

public section
noncomputable section

open Set Real MeasureTheory
namespace GPAM.Six
open Negative

variable {β γ η T : ℝ} {Q ξ C : Field} {V : Jet}

/-- Uniform estimate up to the terminal time, when the rescaled test
is supported in the window. It applies to arbitrary forcing jets. -/
theorem ClosedModelled.tested_forcing (hv : ClosedModelled V Q β γ η T)
    (hr : Range β γ η) (hQ : ContinuousOn Q.uncurry {z | z.1 ∈ Ioc 0 T})
    (hξ : ContinuousOn ξ.uncurry {z | z.1 ∈ Ioc 0 T})
    (hC : ContinuousOn C.uncurry {z | z.1 ∈ Ioc 0 T}) :
    ∀ b : ℝ, 0 < b → b ≤ T → ∀ R : ℝ, ∃ A r : ℝ, 0 < A ∧ 0 < r ∧
    ∀ φ : PlaneTest, ∀ hφ : UnitTest (fun t x => φ (t,x)), ∀ δ : ℝ, ∀ hδ : 0 < δ, δ ≤ r →
    ∀ s ∈ Icc b T, ∀ y ∈ Icc (-R) R,
      tsupport (φ.rescaled hφ hδ s y) ⊆ {p | p.1 ∈ Ioc 0 T} →
      let f := fun z : Point => φ.rescaled hφ hδ s y z •
        ((V.diagonal ξ C).uncurry z - (V.evalForcing ξ C Q s y).uncurry z)
      Integrable f ∧ ‖∫ z, f z‖ ≤ A * δ ^ (γ-β) := by
  intro b hb hbT R
  let p := γ-β
  have hp : 0 < p := sub_pos.mpr hr.regularity
  obtain ⟨A,hA,hg⟩ := hv.reconstructs_forcing hr hξ hC (b/2) (by linarith)
    (by linarith) (R+1)
  have hr' : 0 < radius (b/2) := lt_min zero_lt_one (sqrt_pos_of_pos (by linarith))
  refine ⟨4*A*2^p, radius (b/2) / 2, by positivity, by positivity, ?_⟩
  intro φ hφ δ hδ hδ' s hs y hy hsupport
  let ψ := φ.rescaled hφ hδ s y
  let e (t x : ℝ) := V.diagonal ξ C t x - V.evalForcing ξ C Q s y t x
  let f (z : Point) := ψ z • e z.1 z.2
  obtain ⟨hu,hh,_⟩ := hv.continuous hr hQ
  have hc : ContinuousOn e.uncurry {z | z.1 ∈ Ioc 0 T} := by
    have hu' : ContinuousOn (V.expand Q s y).uncurry {z | z.1 ∈ Ioc 0 T} :=
      (continuousOn_const.add ((hQ.sub continuousOn_const).smul continuousOn_const)).add
        ((continuous_snd.continuousOn.sub continuousOn_const).smul continuousOn_const)
    exact (((hξ.smul hu).sub (hC.smul hh)).sub
      ((hξ.smul hu').sub (hC.smul (continuousOn_const (c := V.h s y))))).congr
        fun z _ => by
          change V.diagonal ξ C z.1 z.2 - V.evalForcing ξ C Q s y z.1 z.2 = _
          rw [Jet.evalForcing_eq]
          rfl
  have hi : Integrable f (volume.prod volume) := by
    refine (integrableOn_iff_integrable_of_support_subset (s := tsupport ψ) ?_).mp
      ((ψ.continuous.continuousOn.smul (hc.mono hsupport)).integrableOn_compact ψ.hasCompactSupport)
    intro z hz
    exact subset_tsupport _ (show ψ z ≠ 0 from fun he => hz (by simp [f,he]))
  change Integrable f ∧ ‖∫ z, f z‖ ≤ _
  rw [Measure.volume_eq_prod,integral_prod f hi]
  refine ⟨hi,?_⟩
  let g (t x : ℝ) := if t ≤ T then e t x else 0
  have hf (t x : ℝ) : f (t,x) = ψ (t,x) • g t x := by
    by_cases ht : t ≤ T
    · simp [f,g,ht]
    have hz : ψ (t,x) = 0 := image_eq_zero_of_notMem_tsupport (fun hz => ht (hsupport hz).2)
    simp [f,hz]
  simp_rw [hf]
  have h₀ : 0 ≤ A * (2*δ)^p := by positivity
  have he : 4 * (A * (2*δ)^p) = 4*A*2^p * δ^p := by
    rw [mul_rpow (by norm_num) hδ.le]
    ring
  refine (norm_test_box (g := g) (s := s) (y := y) hφ hδ h₀ ?_).trans_eq he
  intro t x hd
  by_cases ht : t ≤ T
  · have hh' : 2*δ ≤ radius (b/2) := by linarith
    have hb' := le_min_iff.mp hh'
    have ht' : √|t-s| ≤ 2*δ := le_trans (le_add_of_nonneg_right (abs_nonneg _)) hd
    have hx : |x-y| ≤ 2*δ := le_trans (le_add_of_nonneg_left (sqrt_nonneg _)) hd
    have ht₁ := abs_le.mp ((sqrt_le_sqrt_iff (by linarith : 0 ≤ b/2)).mp (ht'.trans hb'.2))
    have ht'' : t ∈ Icc (b/2) T := ⟨by linarith [hs.1],ht⟩
    have hs' : s ∈ Icc (b/2) T := ⟨by linarith [hs.1],hs.2⟩
    have hx' : x ∈ Icc (-(R+1)) (R+1) :=
      ⟨by linarith [(abs_le.mp hx).1,hy.1,hb'.1],by linarith [(abs_le.mp hx).2,hy.2,hb'.1]⟩
    have hy' : y ∈ Icc (-(R+1)) (R+1) := ⟨by linarith [hy.1],by linarith [hy.2]⟩
    have hm : radius (b/2) ≤ min (radius t) (radius s) :=
      le_min (min_le_min le_rfl (sqrt_le_sqrt ht''.1)) (min_le_min le_rfl (sqrt_le_sqrt hs'.1))
    rw [show g t x = e t x from ite_eq_left ht]
    exact (hg t ht'' x hx' s hs' y hy' (hd.trans (hh'.trans hm))).trans
      (mul_le_mul_of_nonneg_left (rpow_le_rpow (parabolicDist_nonneg ..) hd hp.le) hA.le)
  · simpa only [g,ite_eq_right ht,norm_zero] using h₀

end GPAM.Six
