module

public import GPAM.ReconstructionLimit
public import GPAM.AdjustedSeed

/-! # Powers of the integrated noise times the driver -/

@[expose] public section
noncomputable section
namespace GPAM.Reconstruction

/-- Smooth realisation of (IΞ)^k Ξ. Only a single deterministic
subtraction is used. At k=0 the second term is zero. -/
def powerField (f c : ℝ → ℝ) (n : ℕ) (T : ℝ) (Q : ℝ → ℝ → ℝ) (k : ℕ) : Germ :=
  fun s y t x => (Q t x - Q s y)^k * truncNoise f n T t x -
    (k:ℝ) * (Q t x - Q s y)^(k-1) * truncCounterterm c n T t x

def powerCoeff (Q : ℝ → ℝ → ℝ) (k i : ℕ) : Germ :=
  fun u v s y => (k.choose i : ℝ) * (Q u v - Q s y)^(k-i)

def powerDegree (p : ℝ) (k : ℕ) : ℝ := (k:ℝ) * (2-p) - p

end GPAM.Reconstruction
