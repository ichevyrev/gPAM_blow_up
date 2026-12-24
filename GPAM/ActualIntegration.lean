module

public import GPAM.PlaneConvolution
public import GPAM.AllTimes

/-!
# Projection of the three actual integrated columns before explosion

The space coordinate is on the cover. Its integral is obtained by
multiplying the periodic potential by the output coordinate and subtracting
the first spatial moment of the kernel against the same source. Only past
values enter the formulas.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Real Set Topology
namespace GPAM.Six.Integration
open Negative Moment

variable {χ G : Plane → ℝ} {Q ξ C u : Field} {T t : ℝ}

/-- The two additional primitives use the uncentred columns. -/
def primitives (G : Plane → ℝ) (Q ξ C : Field) : Fields :=
  ⟨Q,planeConv G (coordinate ξ 0 0),planeConv G (Q * ξ - C)⟩

def sample (G : Plane → ℝ) (u : Field) (t x : ℝ) (p : Plane) :=
  G p * u (t-p.1) (x-p.2)

/-- A single triple, differentiable on the smooth past, with the
uncorrected integrals of all three forcing columns. -/
structure RealisesIntegrals (G : Plane → ℝ) (Q ξ C : Field) (T : ℝ) : Prop where
  regular : ∀ t < T, Differentiable ℝ (Q t) ∧ Differentiable ℝ ((primitives G Q ξ C).X t) ∧
    Differentiable ℝ ((primitives G Q ξ C).P t)
  convolution : ∀ z w : Point, z.1 < T → w.1 < T → ∀ i : Basis,
    Integrable (sample G (columnValue ξ C Q z i) w.1 w.2) ∧
    raw (primitives G Q ξ C) z (unit i) w = planeConv G (columnValue ξ C Q z i) w.1 w.2

private def Past (u : Field) (t : ℝ) : Prop :=
  ∃ v, BandKernel v ∧ ∀ s ≤ t, u s = v s

private theorem past_regular (hG : Integrable G) (hz : ∀ s ≤ 0, ∀ x, G (s,x) = 0)
    (hu : Past u t) :
    Differentiable ℝ (planeConv G u t) ∧ ∀ x, Integrable (sample G u t x) := by
  obtain ⟨v,hv,he⟩ := hu
  have hh (x : ℝ) : sample G u t x = sample G v t x := by
    funext p
    rcases le_total 0 p.1 with hp|hp
    · simp only [sample,he _ (sub_le_self t hp)]
    simp [sample,hz p.1 hp p.2]
  have h : planeConv G u t = planeConv G v t :=
    funext fun x => congrArg (fun f : Plane → ℝ => ∫ p, f p) (hh x)
  rw [h]
  refine ⟨plane_dx hG hv t,fun x => ?_⟩
  rw [hh]
  exact plane_integrable hG hv t x

private theorem coordinate_regular (h : Cutoff χ) (hu : Past ξ t) :
    Differentiable ℝ (planeConv (localKernel χ) (coordinate ξ 0 0) t) ∧
    ∀ x, Integrable (sample (localKernel χ) (coordinate ξ 0 0) t x) := by
  obtain ⟨hd,hi⟩ := past_regular (local_integrable h) (fun _ hs x => (causal χ hs x).1) hu
  obtain ⟨hd',hi'⟩ := past_regular (h.integrable 0 1)
    (fun s hs x => by simp [weighted,(causal χ hs x).1]) hu
  have he (x : ℝ) : sample (localKernel χ) (coordinate ξ 0 0) t x =
      (fun p => x * sample (localKernel χ) ξ t x p - sample (weighted χ 0 1) ξ t x p) := by
    funext p
    simp only [sample,coordinate,weighted,pow_zero,pow_one]
    ring
  have hq : planeConv (localKernel χ) (coordinate ξ 0 0) t =
      (fun x => x * planeConv (localKernel χ) ξ t x - planeConv (weighted χ 0 1) ξ t x) := by
    funext x
    change (∫ p, sample (localKernel χ) (coordinate ξ 0 0) t x p) = _
    rw [he x,integral_sub ((hi x).const_mul x) (hi' x),integral_const_mul]
    rfl
  rw [hq]
  refine ⟨(differentiable_id.mul hd).sub hd',fun x => ?_⟩
  rw [he]
  exact ((hi x).const_mul x).sub (hi' x)

private theorem from_past (h : Cutoff χ)
    (hb : ∀ t < T, Past ξ t ∧ Past (Q * ξ - C) t ∧ Q t = planeConv (localKernel χ) ξ t) :
    RealisesIntegrals (localKernel χ) Q ξ C T := by
  have hc := fun (t : ℝ) (ht : t < T) => past_regular (local_integrable h)
    (fun _ hs x => (causal χ hs x).1) (hb t ht).1
  have hp := fun (t : ℝ) (ht : t < T) => past_regular (local_integrable h)
    (fun _ hs x => (causal χ hs x).1) (hb t ht).2.1
  constructor
  · intro t ht
    refine ⟨?_,(coordinate_regular h (hb t ht).1).1,(hp t ht).1⟩
    rw [(hb t ht).2.2]
    exact (hc t ht).1
  intro z w _ hw i
  have hi := (hc w.1 hw).2 w.2
  have hh (v : Field) (hv : Integrable (sample (localKernel χ) v w.1 w.2)) (a : ℝ)
      (he : ∀ t x, columnValue ξ C Q z i t x = v t x - a * ξ t x) :
      Integrable (sample (localKernel χ) (columnValue ξ C Q z i) w.1 w.2) ∧
      planeConv (localKernel χ) (columnValue ξ C Q z i) w.1 w.2 =
        planeConv (localKernel χ) v w.1 w.2 - a * Q w.1 w.2 := by
    have e : sample (localKernel χ) (columnValue ξ C Q z i) w.1 w.2 =
        fun p => sample (localKernel χ) v w.1 w.2 p - a * sample (localKernel χ) ξ w.1 w.2 p := by
      funext p
      simp only [sample,he]
      ring
    constructor
    · rw [e]
      exact hv.sub (hi.const_mul a)
    change (∫ p, sample (localKernel χ) (columnValue ξ C Q z i) w.1 w.2 p) = _
    rw [e,integral_sub hv (hi.const_mul a),integral_const_mul,(hb w.1 hw).2.2]
    rfl
  cases i with
  | driver =>
    exact ⟨hi,by simpa [raw,primitives,unit,columnValue] using congrFun (hb w.1 hw).2.2 w.2⟩
  | space =>
    obtain ⟨h₁,h₂⟩ := hh _ ((coordinate_regular h (hb w.1 hw).1).2 w.2) z.2
      (fun t x => by simp only [columnValue,coordinate]; ring)
    exact ⟨h₁,by simpa [raw,primitives,unit] using h₂.symm⟩
  | product =>
    obtain ⟨h₁,h₂⟩ := hh _ ((hp w.1 hw).2 w.2) (Q z.1 z.2)
      (fun t x => by simp only [columnValue,Pi.sub_apply,Pi.mul_apply]; ring)
    exact ⟨h₁,by simpa [raw,primitives,unit] using h₂.symm⟩

theorem actual_integrals {F f c : ℝ → ℝ} (hu : RealBump F f c) (h : Cutoff χ) (T : ℝ) :
    RealisesIntegrals (localKernel χ) (adjustedLimit F f c (periodize (remainder χ)) T).Q
      (noise f T) (counterterm c T) T := by
  let K := periodize (remainder χ)
  let d := adjustedLimit F f c K T
  apply from_past h
  intro t ht
  obtain ⟨n,hn⟩ := (stable_fields_global hu h.periodic_remainder ht).exists
  obtain ⟨hξ,_,hC⟩ := hu.truncation_bandKernels n T
  have hq (s : ℝ) (hs : s ≤ t) : d.Q s = smoothPotential K (truncNoise f n T) s := by
    rw [truncation_potential hu h.periodic_remainder]
    exact (hn s hs).2.2.symm
  refine ⟨⟨_,hξ,fun s hs => (hn s hs).1.symm⟩,⟨_,Nested.nested_source hξ hC h.periodic_remainder,
    fun s hs => ?_⟩,?_⟩
  · change (d.Q * noise f T - counterterm c T) s = _
    simp only [Pi.sub_apply,Pi.mul_apply,hq s hs,(hn s hs).1,(hn s hs).2.1,K]
  change d.Q t = _
  rw [hq t le_rfl,← plane_eq h hξ]
  funext x
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  rcases le_total 0 p.1 with hp|hp
  · simp only [(hn _ (sub_le_self t hp)).1]
  simp [(causal χ hp p.2).1]

theorem RealisesIntegrals.project {d : Data} {g : ℂ → ℂ} {a : ℝ → ℂ} {u : State}
    {U : Jet} {β γ η : ℝ} (hi : RealisesIntegrals G d.Q ξ C T)
    (h : LiftedExplosion d ξ C g a u U T β γ η) :
    TaylorProjection U (force g U) (primitives G d.Q ξ C)
      (duhamel a ((force g U).diagonal ξ C)) T :=
  h.projection _ _ (fun t ht => (hi.regular t ht.2).2)

end GPAM.Six.Integration
