module

public import GPAM.FrozenBounds
public import GPAM.Centered

/-!
# Decomposing the second level at its base point

Write `Q = W + Y`. We further split the term containing `W(s,y)` from §3
of `counterexample.tex` into `W(t,y)` and the time increment at fixed angle.
This permits testing the resulting product at a common time by the same
dyadic majorant used for the centered product.
-/

@[expose] public section
noncomputable section

namespace GPAM

/-- The expression tested at the base point `(s,y)` in the second estimate. -/
def secondLevel (f c : ℝ → ℝ) (N : ℕ) (T : ℝ) (Q : ℝ → ℝ → ℝ) (s y t x : ℝ) : ℝ :=
  (Q t x - Q s y) * truncNoise f N T t x - truncCounterterm c N T t x

namespace RealBump

variable {F f c : ℝ → ℝ} (h : RealBump F f c)
include h

/-- At fixed angle `y`, only the time regularity of the potential is needed. -/
theorem secondLevel_eq (N : ℕ) (T : ℝ) (Q : ℝ → ℝ → ℝ) :
    secondLevel f c N T Q =
      (fun _ _ => truncZ F f c N T) - (fun _ y => frozenProduct F f N T y) +
        incrementProduct (fun _ => Q - truncW F N T) (truncNoise f N T) +
        incrementProduct (fun y t _ => truncW F N T t y) (truncNoise f N T) := by
  funext s y t x
  simp only [Pi.add_apply, Pi.sub_apply, h.truncZ_eq, frozenProduct, incrementProduct, secondLevel, truncW]
  ring

theorem secondLevel_sub_eq (n m : ℕ) (T : ℝ) (Q R : ℝ → ℝ → ℝ) :
    secondLevel f c n T Q - secondLevel f c m T R =
      (fun _ _ => truncZ F f c n T - truncZ F f c m T) -
      (fun _ y => frozenProduct F f n T y - frozenProduct F f m T y) +
      (incrementProduct (fun _ => Q - truncW F n T) (truncNoise f n T) -
        incrementProduct (fun _ => R - truncW F m T) (truncNoise f m T)) +
      (incrementProduct (fun y t _ => truncW F n T t y) (truncNoise f n T) -
        incrementProduct (fun y t _ => truncW F m T t y) (truncNoise f m T)) := by
  rw [h.secondLevel_eq, h.secondLevel_eq]
  funext s y t x
  simp only [Pi.add_apply, Pi.sub_apply]
  ring

end RealBump
end GPAM
