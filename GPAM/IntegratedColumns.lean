module

public import GPAM.Projected

/-!
# Adjoining the other two integrated columns

The polynomial pair stores the value and spatial slope. The last three
coordinates are the integrals of the forcing columns, in Negative.Basis
order. We prove the algebraic extension and its projection for arbitrary raw
convolution fields. Analytic estimates for an abstract extension are separate.
-/

@[expose] public section
noncomputable section

open Real Set
namespace GPAM.Six.Integration
open Negative

/-- Raw convolutions of the uncentred columns ξ, xξ and Qξ − C. -/
structure Fields where
  Q : Field
  X : Field
  P : Field

abbrev Poly := ℝ × ℝ
abbrev Extended := Poly × Negative.Vector

def shift (w z : Point) (p : Poly) : Poly :=
  (p.1 + (w.2-z.2)*p.2,p.2)

/-- The uncorrected convolution of a linear combination of centred columns. -/
def raw (F : Fields) (z : Point) (v : Negative.Vector) (w : Point) :=
  v.1 * F.Q w.1 w.2 + v.2.1 * (F.X w.1 w.2 - z.2 * F.Q w.1 w.2) +
    v.2.2 * (F.P w.1 w.2 - F.Q z.1 z.2 * F.Q w.1 w.2)

/-- The Taylor subtraction has no linear term on Ξ. -/
def taylor (F : Fields) (z : Point) (v : Negative.Vector) : Poly :=
  (raw F z v z, v.2.1 * (deriv (F.X z.1) z.2 - z.2 * deriv (F.Q z.1) z.2) +
    v.2.2 * (deriv (F.P z.1) z.2 - F.Q z.1 z.2 * deriv (F.Q z.1) z.2))

def realise (F : Fields) (z : Point) (v : Extended) (r : Point) :=
  (shift r z (v.1 - taylor F z v.2)).1 + raw F z v.2 r

/-- The extension formula Γ̂ I = I Γ + J(w) Γ − Γ J(z). -/
def move (F : Fields) (w z : Point) (v : Extended) : Extended :=
  let u := translate F.Q w z v.2
  (shift w z (v.1 - taylor F z v.2) + taylor F w u, u)

theorem shift_trans (r w z : Point) (p : Poly) :
    shift r w (shift w z p) = shift r z p := by
  ext <;> simp [shift]
  ring

theorem raw_consistency (F : Fields) (w z : Point) (v : Negative.Vector) (r : Point) :
    raw F w (translate F.Q w z v) r = raw F z v r := by
  simp only [raw,translate,LinearMap.coe_mk,AddHom.coe_mk]
  ring

theorem move_self (F : Fields) (z : Point) (v : Extended) : move F z z v = v := by
  ext <;> simp [move,translate_self,shift]

theorem move_trans (F : Fields) (r w z : Point) (v : Extended) :
    move F r w (move F w z v) = move F r z v := by
  simp only [move,add_sub_cancel_right,shift_trans,translate_trans]

theorem consistency (F : Fields) (w z : Point) (v : Extended) :
    realise F w (move F w z v) = realise F z v := by
  funext r
  simp only [realise,move,add_sub_cancel_right,shift_trans,raw_consistency]

def includeSolution (v : Negative.Vector) : Extended := ((v.1,v.2.1),(v.2.2,0,0))

theorem restrict_move (F : Fields) (w z : Point) (v : Negative.Vector) :
    move F w z (includeSolution v) = includeSolution (translate F.Q w z v) := by
  ext <;> simp [move,shift,taylor,raw,includeSolution,translate]
  ring

theorem restrict_realise (d : Data) (X P : Field) (z : Point) (v : Negative.Vector) :
    realise ⟨d.Q,X,P⟩ z (includeSolution v) = evaluate d z v := by
  funext w
  simp [realise,shift,taylor,raw,includeSolution,evaluate,translate]
  ring

theorem degrees {β γ η : ℝ} (h : Range β γ η) :
    0 < degree β .driver + 2 ∧ degree β .driver + 2 < 1 ∧ 1 < γ ∧
    γ < degree β .product + 2 ∧ degree β .product + 2 < degree β .space + 2 ∧
    degree β .space + 2 < 2 := by
  simp only [degree]
  exact ⟨by linarith [h.upper],by linarith [h.lower],by linarith [h.lower,h.regularity],
    by linarith [h.cutoff],by linarith [h.lower],by linarith [h.lower]⟩

theorem extended_column (F : Fields) (z w : Point) (i : Basis) :
    realise F z (0,unit i) w =
      raw F z (unit i) w - (shift w z (taylor F z (unit i))).1 := by
  simp [realise,shift]
  ring

theorem extended_value (F : Fields) (z : Point) (i : Basis) :
    realise F z (0,unit i) z = 0 := by
  simp [extended_column,shift,taylor]

theorem extended_derivative (F : Fields) (z : Point)
    (hq : DifferentiableAt ℝ (F.Q z.1) z.2)
    (hx : DifferentiableAt ℝ (F.X z.1) z.2)
    (hp : DifferentiableAt ℝ (F.P z.1) z.2) (i : Basis) :
    HasDerivAt (fun y => realise F z (0,unit i) (z.1,y))
      (if i = .driver then deriv (F.Q z.1) z.2 else 0) z.2 := by
  let v := unit i
  have hc := ((hq.hasDerivAt.const_mul v.1).add
    ((hx.hasDerivAt.sub (hq.hasDerivAt.const_mul z.2)).const_mul v.2.1)).add
    ((hp.hasDerivAt.sub (hq.hasDerivAt.const_mul (F.Q z.1 z.2))).const_mul v.2.2)
  have he := hc.sub ((hasDerivAt_const z.2 (taylor F z v).1).add
    (((hasDerivAt_id' z.2).sub_const z.2).mul_const (taylor F z v).2))
  simp_rw [extended_column]
  apply he.congr_deriv
  cases i <;> simp [v,unit,taylor]

/-- At the base point, the two additional columns have zero value and
zero derivative. This remains true for every choice of smooth primitives. -/
def residual (F : Fields) (H : State) (V : Jet) (t x y : ℝ) :=
  H t y - realise F (t,x) (0,unit .driver) (t,y) • V.u t x -
    realise F (t,x) (0,unit .space) (t,y) • V.a t x -
    realise F (t,x) (0,unit .product) (t,y) • V.h t x

theorem residual_jet (F : Fields) (H : State) (V : Jet) (t x : ℝ)
    (hh : DifferentiableAt ℝ (H t) x) (hq : DifferentiableAt ℝ (F.Q t) x)
    (hx : DifferentiableAt ℝ (F.X t) x) (hp : DifferentiableAt ℝ (F.P t) x) :
    residual F H V t x x = H t x ∧
    HasDerivAt (residual F H V t x) (deriv (H t) x - deriv (F.Q t) x • V.u t x) x := by
  have e := extended_derivative F (t,x) hq hx hp
  refine ⟨by simp [residual,extended_value],?_⟩
  have h := ((hh.hasDerivAt.sub ((e .driver).smul_const (V.u t x))).sub
    ((e .space).smul_const (V.a t x))).sub ((e .product).smul_const (V.h t x))
  simpa using! h

/-- Keep the Taylor polynomial through degree one and the single integral
strictly below γ. The full heat field includes the initial condition. -/
def TaylorProjection (U V : Jet) (F : Fields) (H : State) (T : ℝ) : Prop :=
  (∀ t ∈ Ico 0 T, ∀ x, U.u t x = residual F H V t x x) ∧
  ∀ t ∈ Ioo 0 T, U.h t = V.u t ∧ ∀ x, U.a t x = deriv (residual F H V t x) x

theorem projected_iff (U V : Jet) (F : Fields) (a : ℝ → ℂ) (w : State) (T : ℝ)
    (hd : ∀ t ∈ Ioo 0 T, ∀ x, DifferentiableAt ℝ (duhamel a w t) x ∧
      DifferentiableAt ℝ (F.Q t) x ∧ DifferentiableAt ℝ (F.X t) x ∧
      DifferentiableAt ℝ (F.P t) x) :
    TaylorProjection U V F (duhamel a w) T ↔ Projected U V F.Q a w T := by
  have he (t : ℝ) (ht : t ∈ Ioo 0 T) (x : ℝ) := hd t ht x
  have eq (t : ℝ) (ht : t ∈ Ioo 0 T) (x : ℝ) :=
    (residual_jet F (duhamel a w) V t x (he t ht x).1 (he t ht x).2.1
      (he t ht x).2.2.1 (he t ht x).2.2.2).2.deriv
  constructor
  · rintro ⟨hu,hv⟩
    exact ⟨fun t ht => funext (fun x => by simpa [residual,extended_value] using hu t ht x),
      fun t ht => (hv t ht).1,fun t ht x => ((hv t ht).2 x).trans (eq t ht x)⟩
  intro h
  exact ⟨fun t ht x => by simp [h.value t ht,residual,extended_value],
    fun t ht => ⟨h.noise t ht,fun x => (h.space t ht x).trans (eq t ht x).symm⟩⟩

end GPAM.Six.Integration
