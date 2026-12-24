module

public import GPAM.Coordinate
public import GPAM.HolderHeat
public import GPAM.Symbols
import Mathlib.Tactic.Module

/-!
# The three negative symbols at the auxiliary grading

Coefficients are ordered as Ξ, XΞ, (IΞ)Ξ. On this subspace a change of
base point is a shear, with two entries controlled by the coordinate
and the integrated noise, respectively.
-/

@[expose] public section
noncomputable section

open Real Filter Set Topology

namespace GPAM.Negative

open Symbols

inductive Basis
  | driver
  | space
  | product
deriving DecidableEq

def symbol : Basis → Symbol
  | .driver => .noise 1
  | .space => .noise Forest.space
  | .product => .noise (Forest.integrate 1)

def degree (p : ℝ) : Basis → ℝ
  | .driver => -p
  | .space => 1-p
  | .product => 2-2*p

theorem degree_eq (p : ℝ) (i : Basis) : degree p i = Symbol.degree p (symbol i) := by
  cases i <;> simp [degree, symbol]
  ring

theorem range_symbol {p : ℝ} (hp : 1 < p) (hp' : p < 4/3) :
    Set.range symbol = {t : Symbol | Symbol.degree p t < 0} := by
  rw [Symbol.negative_set hp hp']
  ext t
  constructor
  · rintro ⟨i,rfl⟩
    cases i <;> simp [symbol]
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (rfl|rfl|rfl)
    · exact ⟨.driver, rfl⟩
    · exact ⟨.space, rfl⟩
    · exact ⟨.product, rfl⟩

abbrev Point := ℝ × ℝ
abbrev Vector := ℝ × ℝ × ℝ
abbrev Field := ℝ → ℝ → ℝ

def unit : Basis → Vector
  | .driver => (1,0,0)
  | .space => (0,1,0)
  | .product => (0,0,1)

/-- The off-diagonal entry in the column indexed by i. -/
def entry (Q : Field) (w z : Point) : Basis → ℝ
  | .driver => 0
  | .space => w.2 - z.2
  | .product => Q w.1 w.2 - Q z.1 z.2

def translate (Q : Field) (w z : Point) : Vector →ₗ[ℝ] Vector where
  toFun v := (v.1 + (w.2-z.2)*v.2.1 + (Q w.1 w.2 - Q z.1 z.2)*v.2.2, v.2)
  map_add' v u := by
    ext <;> simp
    ring
  map_smul' r v := by
    ext <;> simp
    ring

theorem column (Q : Field) (w z : Point) (i : Basis) :
    translate Q w z (unit i) = unit i + entry Q w z i • unit .driver := by
  cases i <;> ext <;> simp [translate, unit, entry]

theorem translate_self (Q : Field) (z : Point) (v : Vector) :
    translate Q z z v = v := by simp [translate]

theorem translate_trans (Q : Field) (x w z : Point) (v : Vector) :
    translate Q x w (translate Q w z v) = translate Q x z v := by
  ext <;> simp [translate]
  ring

/-- The three distributions at the origin before centering. -/
structure Data where
  noise : PlaneDistribution
  spatial : PlaneDistribution
  product : PlaneDistribution
  Q : Field

def realise (d : Data) (z : Point) (v : Vector) : PlaneDistribution :=
  v.1 • d.noise + v.2.1 • (d.spatial - z.2 • d.noise) +
    v.2.2 • (d.product - d.Q z.1 z.2 • d.noise)

theorem consistency (d : Data) (w z : Point) (v : Vector) :
    realise d w (translate d.Q w z v) = realise d z v := by
  simp only [realise, translate, LinearMap.coe_mk, AddHom.coe_mk]
  module

theorem entry_bound {Q : Field} {p C : ℝ} (h : ParabolicHolder Q (2-p) C)
    (w z : Point) (i : Basis) :
    |entry Q w z i| ≤ max 1 C *
      parabolicDist w.1 w.2 z.1 z.2 ^ (degree p i - degree p .driver) := by
  have hd := parabolicDist_nonneg w.1 w.2 z.1 z.2
  cases i with
  | driver => simp only [entry, abs_zero]; positivity
  | space =>
    rw [entry, degree, degree, show 1 - p - -p = 1 by ring, rpow_one]
    exact (le_add_of_nonneg_left (Real.sqrt_nonneg _)).trans
      (le_mul_of_one_le_left hd (le_max_left ..))
  | product =>
    rw [entry, degree, degree, show 2-2*p - -p = 2-p by ring]
    exact (h.holder ..).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))

theorem entry_error {Q R : Field} {p ε : ℝ} (hε : 0 < ε) (h : ParabolicHolder (Q-R) (2-p) ε)
    (w z : Point) (i : Basis) :
    |entry Q w z i - entry R w z i| ≤ ε *
      parabolicDist w.1 w.2 z.1 z.2 ^ (degree p i - degree p .driver) := by
  have hd := parabolicDist_nonneg w.1 w.2 z.1 z.2
  cases i with
  | driver => simp only [entry, sub_self, abs_zero]; positivity
  | space => simp only [entry, sub_self, abs_zero]; positivity
  | product =>
    rw [entry, entry, degree, degree, show 2-2*p - -p = 2-p by ring,
      sub_sub_sub_comm]
    exact h.holder ..

end GPAM.Negative
