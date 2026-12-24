module

public import GPAM.EntireBounds
public import GPAM.SpatialLevelFrozen

/-!
# The equal-time centred second level

The spatial test and the potential subtraction have the same centre. The
time increment in the space-time decomposition vanishes on this slice.
-/

@[expose] public section
noncomputable section

open Real MeasureTheory

namespace GPAM.Six
open Negative

variable {F f c : ℝ → ℝ} {K : Field} {β : ℝ}

/-- Spatial tests at precisely the point of subtraction in the second level. -/
def SpatialLevelBound (B : ℝ → ℝ → Field) (a C : ℝ) : Prop :=
  ∀ (t : ℝ) (φ : ℝ → ℝ), UnitSlice φ → ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ y,
    |spatialPair (B t y t) φ δ y| ≤ C * δ ^ a

private structure Controlled (u : ℝ → Field) (a C : ℝ) : Prop where
  continuous : ∀ y, Continuous (u y).uncurry
  bound : ∀ (t : ℝ) (φ : ℝ → ℝ), UnitSlice φ → ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ y,
    |spatialPair (u y t) φ δ y| ≤ C * δ ^ a

variable {u v : ℝ → Field} {a B C D : ℝ}

private theorem controlled_of_spatial (hu : ∀ y, Continuous (u y).uncurry)
    (h : ∀ y, SpatialBound (u y) a C) : Controlled u a C :=
  ⟨hu, fun t φ hφ δ hδ hd y => h y t φ hφ δ hδ hd y⟩

private theorem Controlled.sub (hu : Controlled u a C) (hv : Controlled v a D) :
    Controlled (u - v) a (C + D) := by
  refine ⟨fun y => (hu.continuous y).sub (hv.continuous y), ?_⟩
  intro t φ hφ δ hδ hd y
  rw [Pi.sub_apply, spatialPair_sub (hu.continuous y) (hv.continuous y) hφ hδ, add_mul]
  exact (abs_sub _ _).trans (add_le_add (hu.bound t φ hφ δ hδ hd y) (hv.bound t φ hφ δ hδ hd y))

private theorem Controlled.neg (hu : Controlled u a C) : Controlled (-u) a C := by
  refine ⟨fun y => (hu.continuous y).neg, ?_⟩
  intro t φ hφ δ hδ hd y
  simpa only [spatialPair, Pi.neg_apply, neg_mul, integral_neg, abs_neg]
    using hu.bound t φ hφ δ hδ hd y

private theorem Controlled.add (hu : Controlled u a C) (hv : Controlled v a D) :
    Controlled (u + v) a (C + D) := by
  simpa only [sub_neg_eq_add] using hu.sub hv.neg

/-- The equal-time version of the multiplier estimate gains a full power
of the spatial scale before relaxing the exponent. -/
theorem spatial_increment_sharp {Y g : Field} (hg : SpatialBound g (-β) C)
    (hY : DerivativeBound Y B) (hB : 0 < B) (t : ℝ) {φ : ℝ → ℝ} (hφ : UnitSlice φ)
    {δ : ℝ} (hδ : 0 < δ) (hd : δ ≤ 1) (y : ℝ) :
    |spatialPair (fun x => (Y t x - Y t y) * g t x) φ δ y| ≤
      8 * B * C * δ ^ (1 - β) := by
  let ψ (x : ℝ) := scaledIncrement Y B δ t y 0 x * φ x
  have hψ : UnitSlice ψ := hY.scaled_slice hB hδ hd t y (by simp) hφ
  have he (x : ℝ) : (Y t x - Y t y) * g t x * spatialTest δ y φ x =
      8 * B * δ * (g t x * spatialTest δ y ψ x) := by
    simp only [spatialTest, ψ, scaledIncrement, mul_zero, add_zero, mul_div_cancel₀ _ hδ.ne',
      add_sub_cancel]
    field_simp
  have hp : spatialPair (fun x => (Y t x - Y t y) * g t x) φ δ y =
      8 * B * δ * spatialPair (g t) ψ δ y := by simp_rw [spatialPair, he, integral_const_mul]
  rw [hp, abs_mul, abs_of_pos (by positivity : 0 < 8 * B * δ)]
  refine (mul_le_mul_of_nonneg_left (hg t ψ hψ δ hδ hd y)
    (by positivity : 0 ≤ 8 * B * δ)).trans_eq ?_
  rw [sub_eq_add_neg, rpow_add hδ, rpow_one]
  ring

def spatialIncrement (Y g : Field) (y t x : ℝ) : ℝ :=
  (Y t x - Y t y) * g t x

private theorem inc_bound {Y g : Field} (hg : SpatialBound g (-β) C)
    (hc : Continuous g.uncurry) (hY : DerivativeBound Y B) (hB : 0 < B) (hC : 0 < C)
    (hb : 1 < β) : Controlled (spatialIncrement Y g) (2 - 2 * β) (8 * B * C) := by
  refine ⟨fun y => (hY.continuous.sub (hY.continuous.comp
    (continuous_fst.prodMk (continuous_const (y := y))))).mul hc, ?_⟩
  intro t φ hφ δ hδ hd y
  exact (spatial_increment_sharp hg hY hB t hφ hδ hd y).trans
    (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_ge hδ hd (by linarith)) (by positivity))

private theorem inc_sub (Y V g k : Field) :
    spatialIncrement Y g - spatialIncrement V k =
      spatialIncrement Y (g - k) + spatialIncrement (Y - V) k := by
  funext y t x
  simp only [spatialIncrement, Pi.sub_apply, Pi.add_apply]
  ring

/-- The equal-time decomposition from §3 for an arbitrary potential. -/
theorem spatial_split (h : RealBump F f c) (n : ℕ) (T : ℝ) (Q : Field) :
    (fun y t => secondLevel f c n T Q t y t) =
      (fun _ => truncZ F f c n T) - frozenProduct F f n T +
        spatialIncrement (Q - truncPotential F n T) (truncNoise f n T) := by
  funext y t x
  simp only [secondLevel, h.truncZ_eq, frozenProduct, truncW, spatialIncrement,
    Pi.sub_apply, Pi.add_apply]
  ring

private theorem of_controlled {G : ℝ → ℝ → Field}
    (hu : Controlled (fun y t => G t y t) a C) : SpatialLevelBound G a C := hu.bound

/-- The two equal-time estimates of Proposition 3.2, from the bounds for
the driver and mean-zero product. Both cutoffs tend to infinity independently. -/
theorem Remainder.spatial_level (hK : Remainder K) (hk : BoundedPartials K)
    (h : RealBump F f c) (T : ℝ) (hb : 1 < β) (hb' : β < 4 / 3)
    (hu : ∃ A : ℝ, 0 < A ∧ ∀ n : ℕ, SpatialBound (truncNoise f n T) (-β) A ∧
      SpatialBound (truncZ F f c n T) (2 - 2 * β) A)
    (hv : ∀ ε : ℝ, 0 < ε → ∃ J : ℕ, ∀ m ≥ J, ∀ n ≥ J,
      SpatialBound (truncNoise f n T - truncNoise f m T) (-β) ε ∧
      SpatialBound (truncZ F f c n T - truncZ F f c m T) (2 - 2 * β) ε) :
    (∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      SpatialLevelBound (secondLevel f c n T (adjustedPotential F f K n T)) (2 - 2 * β) C) ∧
    (∀ ε : ℝ, 0 < ε → ∃ J : ℕ, ∀ m ≥ J, ∀ n ≥ J,
      SpatialLevelBound (secondLevel f c n T (adjustedPotential F f K n T) -
        secondLevel f c m T (adjustedPotential F f K m T)) (2 - 2 * β) ε) := by
  obtain ⟨A, hA, hξ⟩ := hu
  obtain ⟨B, hB, hQ⟩ := hK.correction_bounds hk h
  obtain ⟨⟨D, hD, hf⟩, hf'⟩ := spatial_frozen h hb hb'
  refine ⟨⟨A + D + 8 * B * A, by positivity, ?_⟩, ?_⟩
  · intro n
    apply of_controlled
    rw [spatial_split h]
    exact Controlled.add
      (Controlled.sub
        (controlled_of_spatial (fun _ => (h.smooth_truncZ n T).continuous) (fun _ => (hξ n).2))
        (controlled_of_spatial (h.continuous_frozenProduct n T) (fun y => hf T y n)))
      (inc_bound (hξ n).1 (h.smooth_truncNoise n T).continuous (hQ T n).1 hB hA hb)
  intro ε hε
  let L := 2 + 8 * B + 8 * A
  have hL : 0 < L := by unfold L; positivity
  let η := ε / L
  have hη : 0 < η := div_pos hε hL
  obtain ⟨I, hi⟩ := hv η hη
  obtain ⟨J, hj⟩ := hf' η hη
  obtain ⟨P, hp⟩ := hK.correction_cauchy hk h hη
  refine ⟨max I (max J P), ?_⟩
  intro m hm n hn
  simp only [ge_iff_le, max_le_iff] at hm hn
  obtain ⟨hmI, hmJ, hmP⟩ := hm
  obtain ⟨hnI, hnJ, hnP⟩ := hn
  obtain ⟨hdriver, hprod⟩ := hi m hmI n hnI
  have he : η + η + (8 * B * η + 8 * η * A) = ε :=
    calc
      _ = L * η := by unfold L; ring
      _ = ε := mul_div_cancel₀ _ hL.ne'
  rw [← he]
  apply of_controlled
  change Controlled ((fun y t => secondLevel f c n T (adjustedPotential F f K n T) t y t) -
    (fun y t => secondLevel f c m T (adjustedPotential F f K m T) t y t)) _ _
  rw [spatial_split h, spatial_split h, add_sub_add_comm, sub_sub_sub_comm, inc_sub]
  exact Controlled.add
    (Controlled.sub
      (controlled_of_spatial
        (fun _ => (h.smooth_truncZ n T).continuous.sub (h.smooth_truncZ m T).continuous)
        (fun _ => hprod))
      (controlled_of_spatial
        (fun y => (h.continuous_frozenProduct n T y).sub (h.continuous_frozenProduct m T y))
        (fun y => hj T y m hmJ n hnJ)))
    (Controlled.add
      (inc_bound hdriver
        ((h.smooth_truncNoise n T).continuous.sub (h.smooth_truncNoise m T).continuous)
        (hQ T n).1 hB hη hb)
      (inc_bound (hξ m).1 (h.smooth_truncNoise m T).continuous (hp T m hmP n hnP).1 hη hA hb))

end GPAM.Six
