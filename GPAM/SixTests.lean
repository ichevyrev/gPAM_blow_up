module

public import GPAM.Maximal

/-!
# Testing the reconstruction against parabolically rescaled functions

Both pointwise reconstruction estimates imply the distributional estimates
on closed subcylinders at positive times. We exhibit a uniform upper scale
so that the entire rescaled test lies in a slightly larger smooth window.
-/

@[expose] public section
noncomputable section

open Set Real MeasureTheory
open scoped ContDiff
namespace GPAM.Six
open Negative

variable {U : Jet} {γ β η T : ℝ}

/-- The local positive-order reconstruction estimate on the solution
side, with Π expressed by Jet.expand_columns. -/
def ReconstructsSolution (U : Jet) (Q : Field) (γ T : ℝ) (u : State) : Prop :=
  ∀ b S : ℝ, 0 < b → b ≤ S → S < T → ∀ R : ℝ, ∃ A : ℝ, 0 < A ∧
    ∀ t ∈ Icc b S, ∀ x ∈ Icc (-R) R, ∀ s ∈ Icc b S, ∀ y ∈ Icc (-R) R,
      parabolicDist t x s y ≤ min (radius t) (radius s) →
      ‖u t x - U.expand Q s y t x‖ ≤ A * parabolicDist t x s y ^ γ

theorem Modelled.reconstructs {Q : Field} (h : Modelled U Q β γ η T) (hr : Range β γ η) :
    ReconstructsSolution U Q γ T U.u := by
  intro b S hb _ hS R
  obtain ⟨C,hC,hc⟩ := h S hS R
  have h₀ : 0 < radius b := lt_min zero_lt_one (sqrt_pos_of_pos hb)
  refine ⟨C / radius b ^ (γ-η), by positivity, ?_⟩
  intro t ht x hx s hs y hy hd
  have h₁ : radius b ≤ min (radius t) (radius s) :=
    le_min (min_le_min le_rfl (sqrt_le_sqrt ht.1)) (min_le_min le_rfl (sqrt_le_sqrt hs.1))
  have h₂ : 0 ≤ γ-η := by linarith [hr.lower,hr.initial,hr.regularity]
  rw [div_mul_eq_mul_div, le_div_iff₀' (rpow_pos_of_pos h₀ _)]
  exact (mul_le_mul_of_nonneg_right (rpow_le_rpow h₀.le h₁ h₂) (norm_nonneg _)).trans
    (hc.increments t ⟨hb.trans_le ht.1,ht.2⟩ x hx s ⟨hb.trans_le hs.1,hs.2⟩ y hy hd).1

theorem ReconstructsSolution.unique {Q : Field} {u : State}
    (h : ReconstructsSolution U Q γ T u) (hγ : 0 < γ) (t : ℝ) (ht : t ∈ Ioo 0 T) :
    u t = U.u t := by
  funext x
  obtain ⟨_,_,ha⟩ := h t t ht.1 le_rfl ht.2 |x|
  have hx : x ∈ Icc (-|x|) |x| := ⟨neg_abs_le _,le_abs_self _⟩
  have he := ha t (left_mem_Icc.mpr le_rfl) x hx t (left_mem_Icc.mpr le_rfl) x hx
    (by simp [parabolicDist, radius, sqrt_nonneg])
  simpa [Jet.expand, parabolicDist, zero_rpow hγ.ne', sub_eq_zero] using he

/-- Test the difference between the reconstruction and the model based
at (s,y). The test class is the same as for the model bounds. -/
def TestedReconstruction (w : State) (G : ℝ → ℝ → State) (p T : ℝ) : Prop :=
  ∀ b S : ℝ, 0 < b → b ≤ S → S < T → ∀ R : ℝ, ∃ A r : ℝ, 0 < A ∧ 0 < r ∧
    ∀ φ : PlaneTest, ∀ hφ : UnitTest (fun t x => φ (t,x)), ∀ δ : ℝ, ∀ hδ : 0 < δ, δ ≤ r →
    ∀ s ∈ Icc b S, ∀ y ∈ Icc (-R) R,
      let f := fun z : Point => φ.rescaled hφ hδ s y z • (w.uncurry z - (G s y).uncurry z)
      Integrable f ∧ ‖∫ z, f z‖ ≤ A * δ ^ p

variable {p : ℝ} {w : State} {G : ℝ → ℝ → State}

theorem TestedReconstruction.of_pointwise (hp : 0 < p)
    (hw : ContinuousOn w.uncurry {z | z.1 ∈ Ioo 0 T})
    (hG : ∀ s y, ContinuousOn (G s y).uncurry {z | z.1 ∈ Ioo 0 T})
    (h : ∀ b S : ℝ, 0 < b → b ≤ S → S < T → ∀ R : ℝ, ∃ A : ℝ, 0 < A ∧
      ∀ t ∈ Icc b S, ∀ x ∈ Icc (-R) R, ∀ s ∈ Icc b S, ∀ y ∈ Icc (-R) R,
        parabolicDist t x s y ≤ min (radius t) (radius s) →
        ‖w t x - G s y t x‖ ≤ A * parabolicDist t x s y ^ p) :
    TestedReconstruction w G p T := by
  intro b S hb hbS hS R
  obtain ⟨A,hA,hg⟩ := h (b/2) ((S+T)/2) (by linarith) (by linarith) (by linarith) (R+1)
  have hr : 0 < radius (b/2) := lt_min zero_lt_one (sqrt_pos_of_pos (by linarith))
  have hsqrt : 0 < √((T-S)/2) := sqrt_pos_of_pos (by linarith)
  refine ⟨4*A*2^p, min (radius (b/2)) (√((T-S)/2)) / 2, by positivity, by positivity, ?_⟩
  intro φ hφ δ hδ hδ' s hs y hy
  have hh := le_min_iff.mp (by linarith : 2*δ ≤ min (radius (b/2)) (√((T-S)/2)))
  have hb' := le_min_iff.mp hh.1
  let f := fun z : Point => φ.rescaled hφ hδ s y z • (w.uncurry z - (G s y).uncurry z)
  have hi : Integrable f (volume.prod volume) := by
    let B := Icc (s-δ^2) (s+δ^2) ×ˢ Icc (y-δ) (y+δ)
    have h₁ := (le_sqrt (by positivity) (by linarith : 0 ≤ b/2)).mp
      (show δ ≤ √(b/2) by linarith [hb'.2])
    have h₂ := (le_sqrt (by positivity) (by linarith : 0 ≤ (T-S)/2)).mp
      (show δ ≤ √((T-S)/2) by linarith [hh.2])
    have hs' : B ⊆ {z : Point | z.1 ∈ Ioo 0 T} := fun z hz =>
      ⟨by linarith [hs.1,hz.1.1],by linarith [hs.2,hz.1.2]⟩
    apply (integrableOn_iff_integrable_of_support_subset (s := B) ?_).mp
    · exact ((φ.rescaled hφ hδ s y).continuous.continuousOn.smul
        ((hw.sub (hG s y)).mono hs')).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    · intro z hz
      have hn : φ.rescaled hφ hδ s y z ≠ 0 := by
        intro he
        exact hz (by simp [f,he])
      exact ⟨by_contra fun ht => hn (hφ.scaledTest_time_zero hδ ht),
        by_contra fun hx => hn (hφ.scaledTest_space_zero hδ hx)⟩
  change Integrable f ∧ ‖∫ z, f z‖ ≤ _
  rw [Measure.volume_eq_prod,integral_prod f hi]
  refine ⟨hi,?_⟩
  have h₀ : 0 ≤ A * (2*δ)^p := by positivity
  have he : 4 * (A * (2*δ)^p) = 4*A*2^p * δ^p := by
    rw [mul_rpow (by norm_num) hδ.le]
    ring
  refine (norm_test_box (g := fun t x => w t x - G s y t x) (s := s) (y := y) hφ hδ h₀ ?_).trans_eq he
  intro t x hd
  have ht : √|t-s| ≤ 2*δ := le_trans (le_add_of_nonneg_right (abs_nonneg _)) hd
  have hx : |x-y| ≤ 2*δ := le_trans (le_add_of_nonneg_left (sqrt_nonneg _)) hd
  have ht₁ := abs_le.mp ((sqrt_le_sqrt_iff (by linarith : 0 ≤ b/2)).mp (ht.trans hb'.2))
  have ht₂ := abs_le.mp ((sqrt_le_sqrt_iff (by linarith : 0 ≤ (T-S)/2)).mp (ht.trans hh.2))
  have ht' : t ∈ Icc (b/2) ((S+T)/2) := ⟨by linarith [hs.1],by linarith [hs.2]⟩
  have hs' : s ∈ Icc (b/2) ((S+T)/2) := ⟨by linarith [hs.1],by linarith [hs.2]⟩
  have hx' : x ∈ Icc (-(R+1)) (R+1) :=
    ⟨by linarith [(abs_le.mp hx).1,hy.1,hb'.1],by linarith [(abs_le.mp hx).2,hy.2,hb'.1]⟩
  have hy' : y ∈ Icc (-(R+1)) (R+1) := ⟨by linarith [hy.1],by linarith [hy.2]⟩
  have hm : radius (b/2) ≤ min (radius t) (radius s) :=
    le_min (min_le_min le_rfl (sqrt_le_sqrt ht'.1)) (min_le_min le_rfl (sqrt_le_sqrt hs'.1))
  exact (hg t ht' x hx' s hs' y hy' (hd.trans (hh.1.trans hm))).trans
    (mul_le_mul_of_nonneg_left (rpow_le_rpow (parabolicDist_nonneg ..) hd hp.le) hA.le)

private theorem expand_continuous {Q : Field} (hQ : Continuous Q.uncurry) (U : Jet) (s y : ℝ) :
    Continuous (U.expand Q s y).uncurry :=
  (continuous_const.add ((hQ.sub continuous_const).smul continuous_const)).add
    ((continuous_snd.sub continuous_const).smul continuous_const)

theorem ReconstructsSolution.tested {Q : Field} (h : ReconstructsSolution U Q γ T w)
    (hγ : 0 < γ) (hw : ContinuousOn w.uncurry {z | z.1 ∈ Ioo 0 T}) (hQ : Continuous Q.uncurry) :
    TestedReconstruction w (U.expand Q) γ T :=
  TestedReconstruction.of_pointwise hγ hw (fun s y => (expand_continuous hQ U s y).continuousOn) h

theorem Reconstructs.tested {V : Jet} {ξ C : Field} {d : Data}
    (h : Reconstructs V ξ C d.Q p T w) (hp : 0 < p) (hd : SmoothWindow d ξ C T)
    (hw : ContinuousOn w.uncurry {z | z.1 ∈ Ioo 0 T}) :
    TestedReconstruction w (V.evalForcing ξ C d.Q) p T := by
  refine TestedReconstruction.of_pointwise hp hw ?_ h
  intro s y
  have hj : {z : Point | z.1 ∈ Ioo 0 T} ⊆ {z | z.1 < T} := fun _ hz => hz.2
  have he : (V.evalForcing ξ C d.Q s y).uncurry = fun z : Point =>
      ξ z.1 z.2 • V.expand d.Q s y z.1 z.2 - C z.1 z.2 • V.h s y :=
    funext fun z => V.evalForcing_eq ξ C d.Q s y z.1 z.2
  rw [he]
  exact ((hd.driver.continuousOn.mono hj).smul
    (expand_continuous hd.continuous V s y).continuousOn).sub
    ((hd.subtraction.continuousOn.mono hj).smul continuousOn_const)

/-- The two reconstruction bounds at precisely the orders γ and γ−β.
The pairing integrals exist as Bochner integrals on space-time. -/
theorem Solution.tested {d : Data} {ξ C : Field} {g : ℂ → ℂ} {a : ℝ → ℂ}
    (h : Solution d ξ C g a β γ η T U) (hr : Range β γ η) (hg : ContDiff ℝ ∞ g) :
    TestedReconstruction U.u (U.expand d.Q) γ T ∧
    TestedReconstruction ((force g U).diagonal ξ C) ((force g U).evalForcing ξ C d.Q)
      (γ-β) T := by
  have hu : ContinuousOn U.u.uncurry {z | z.1 ∈ Ioo 0 T} :=
    (h.modelled.continuous hr h.window.continuous h.trace).mono
      (fun _ hz => Ioo_subset_Ico_self hz)
  refine ⟨(h.modelled.reconstructs hr).tested (by linarith [hr.lower,hr.regularity])
    hu h.window.continuous, (reconstruct hr h.window h.forcing).tested
      (sub_pos.mpr hr.regularity) h.window ?_⟩
  obtain ⟨_,_,hp⟩ := h.equation
  have hj : {z : Point | z.1 ∈ Ioo 0 T} ⊆ {z | z.1 < T} := fun _ hz => hz.2
  have hv := hg.continuous.comp_continuousOn hu
  have hh : ContinuousOn U.h.uncurry {z | z.1 ∈ Ioo 0 T} :=
    hv.congr fun z hz => congrFun (hp.noise z.1 hz) z.2
  have hd : Continuous (fderiv ℝ g) := (hg.fderiv_right (m := ∞) (by simp)).continuous
  exact ((h.window.driver.continuousOn.mono hj).smul hv).sub
    ((h.window.subtraction.continuousOn.mono hj).smul ((hd.comp_continuousOn hu).clm_apply hh))

end GPAM.Six
