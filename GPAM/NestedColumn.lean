module

public import GPAM.NestedRegrading
public import GPAM.EntirePast
public import GPAM.DensityPair
public import GPAM.CausalConvolution

/-!
# Realisation of the first nested term on smooth inputs

The formulas retain both Taylor conventions at the integer threshold.
For the approximating pairs of Proposition 4.1 they give exact stabilisation
in the smooth past. This is separate from bounds across the singular time.
-/

@[expose] public section
noncomputable section

open Real Set Filter Topology MeasureTheory
namespace GPAM.Six
open Negative Osc

variable {F f c : ℝ → ℝ} {β p T S : ℝ} {K ξ C : Field}

/-- The smooth potential of each intermediate driver agrees with the
original Fourier construction, using the same remainder on the full axis. -/
theorem truncation_potential (h : RealBump F f c) (hK : Remainder K) (T : ℝ) (n : ℕ) :
    smoothPotential K (truncNoise f n T) = adjustedPotential F f K n T := by
  rw [smoothPotential,gaussian_truncation h n T,adjustedPotential]
  congr 1
  have hu := (h.truncation_bandKernels n T).1
  obtain ⟨B,hb⟩ := hu.band
  funext t
  obtain ⟨L,hL,_,he⟩ := hK.cut (max (t+B) (t-T+(log 2)⁻¹))
  rw [← conv_sameBelow hb (fun s hs => he s (hs.trans (le_max_left ..))) t le_rfl,
    conv_eq_kernelConv hL hu (T := T) (fun s hs x => (truncations_outside_band F f c n hs x).1)]
  funext x
  refine setIntegral_congr_fun compact_sourceBand.measurableSet fun y hy => ?_
  rw [he _ (le_trans (by linarith [hy.1.1] : t-(T+y.1) ≤ t-T+(log 2)⁻¹) (le_max_right ..))]

theorem truncation_pair (h : RealBump F f c) (hK : Remainder K) (T : ℝ) (n : ℕ) :
    pairModel K (truncNoise f n T) (truncCounterterm c n T) = adjustedTruncation F f c K T n := by
  have hd := smooth_model_global h hK T n
  have hc : Continuous (adjustedPotential F f K n T).uncurry := hd.potential.continuous
  simp only [pairModel,smoothPair,canonical,truncation_potential h hK,adjustedTruncation,
    adjustedProduct,inducedDistribution_sub (u := adjustedPotential F f K n T * truncNoise f n T) (hc.mul hd.driver.continuous) hd.subtraction.continuous,
    h.coordinate_distribution,zero_smul,sub_zero]

namespace Nested

def slope (Q P : Field) (z : Point) :=
  deriv (P z.1) z.2 - Q z.1 z.2 * deriv (Q z.1) z.2

def linear (β : ℝ) (Q P : Field) (z : Point) :=
  if 1 < 4-2*β then slope Q P z else 0

def primitive (β : ℝ) (Q P : Field) (z w : Point) :=
  P w.1 w.2 - P z.1 z.2 - Q z.1 z.2 * (Q w.1 w.2 - Q z.1 z.2) -
    linear β Q P z * (w.2-z.2)

/-- The extra subtraction is dictated by reconstruction of the lower
product. Multiplying the integrated column by ξ alone omits this term. -/
def column (β : ℝ) (Q P ξ C : Field) (z w : Point) :=
  primitive β Q P z w * ξ w.1 w.2 - (Q w.1 w.2 - Q z.1 z.2) * C w.1 w.2

theorem diagonal (β : ℝ) (Q P ξ C : Field) (z : Point) : column β Q P ξ C z z = 0 := by
  simp [column,primitive]

theorem reexpand (β : ℝ) (Q P ξ C : Field) (z w r : Point) :
    column β Q P ξ C z r - column β Q P ξ C w r =
      primitive β Q P z w * columnValue ξ C Q w .driver r.1 r.2 +
      (Q w.1 w.2 - Q z.1 z.2) * columnValue ξ C Q w .product r.1 r.2 +
      (linear β Q P w - linear β Q P z) * columnValue ξ C Q w .space r.1 r.2 := by
  simp only [column,primitive,columnValue,coordinate]
  ring

theorem restore (hp : p < 4/3) (β : ℝ) (Q P ξ C : Field) (z w : Point) :
    column β Q P ξ C z w = column p Q P ξ C z w +
      (if 3/2 ≤ β then slope Q P z else 0) * columnValue ξ C Q z .space w.1 w.2 := by
  have he : 1 < 4-2*p := by linarith
  simp only [column,primitive,linear,columnValue,coordinate,he,ite_true]
  split_ifs <;> linarith

def smoothColumn (β : ℝ) (K ξ C : Field) :=
  let Q := smoothPotential K ξ
  column β Q (smoothPotential K (Q * ξ - C)) ξ C

theorem potential_agrees {u v : Field} (hk : Remainder K) (he : ∀ t ≤ S, u t = v t)
    (s : ℝ) (hs : s ≤ S) : smoothPotential K u s = smoothPotential K v s := by
  funext x
  simp only [smoothPotential,Pi.sub_apply]
  congr 1
  · apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    simp only [he _ (sub_le_self s (le_of_lt ht) |>.trans hs)]
  apply setIntegral_congr_fun (MeasurableSet.univ.prod measurableSet_Icc)
  intro p _
  rcases le_or_gt p.1 S with hp|hp
  · simp only [he _ hp]
  simp [hk.causal _ (by linarith : s - p.1 < 0)]

theorem column_agrees {ξ' C' : Field} (hk : Remainder K) (hξ : ∀ t ≤ S, ξ t = ξ' t)
    (hC : ∀ t ≤ S, C t = C' t) (z w : Point) (hz : z.1 ≤ S) (hw : w.1 ≤ S) :
    smoothColumn β K ξ C z w = smoothColumn β K ξ' C' z w := by
  have ha := potential_agrees hk hξ
  have hb (t : ℝ) (ht : t ≤ S) :
      (smoothPotential K ξ * ξ - C) t = (smoothPotential K ξ' * ξ' - C') t := by
    simp only [Pi.sub_apply,Pi.mul_apply,ha t ht,hξ t ht,hC t ht]
  have hc := potential_agrees hk hb
  simp only [smoothColumn,column,primitive,linear,slope,ha _ hz,ha _ hw,hc _ hz,hc _ hw,
    hξ _ hw,hC _ hw]

/-- The uncentred input of the extra integration is again smooth,
periodic and compactly supported in time. -/
theorem nested_source (hξ : BandKernel ξ) (hC : BandKernel C) (hK : Remainder K) :
    BandKernel (smoothPotential K ξ * ξ - C) := by
  have hh := gaussian_lift hK hξ
  have hu : BandKernel (smoothPotential K ξ * ξ) := by
    obtain ⟨B,hB⟩ := hξ.band
    exact ⟨hh.potential.mul hξ.smooth,fun t => (hh.periodic t).mul (hξ.periodic t),
      B,fun t ht => by simp [hB t ht]⟩
  exact hu.sub hC

theorem stable_nested (h : RealBump F f c) (hK : Remainder K) (hS : S < T) :
    ∀ᶠ n in atTop, ∀ β : ℝ, ∀ z w : Point, z.1 ≤ S → w.1 ≤ S →
      smoothColumn β K (truncNoise f n T) (truncCounterterm c n T) z w =
        smoothColumn β K (noise f T) (counterterm c T) z w := by
  filter_upwards [stable_fields_global h hK hS] with n hn β
  exact column_agrees hK (fun t ht => (hn t ht).1) (fun t ht => (hn t ht).2.1)

open scoped ContDiff

/-- The first genuinely nested column at a fixed cutoff uses the
same Taylor convention and the same two lower potentials as the paper. -/
theorem nested_truncation (h : RealBump F f c) (hK : Remainder K) (T β : ℝ) (n : ℕ) :
    let Q := adjustedPotential F f K n T
    let P := smoothPotential K (adjustedProduct F f c K n T)
    let ξ := truncNoise f n T
    let C := truncCounterterm c n T
    BandKernel (adjustedProduct F f c K n T) ∧ ContDiff ℝ ∞ P.uncurry ∧
    smoothColumn β K ξ C = column β Q P ξ C := by
  obtain ⟨hξ,_,hC⟩ := h.truncation_bandKernels n T
  have hh := nested_source hξ hC hK
  rw [truncation_potential h hK] at hh
  refine ⟨hh,(gaussian_lift hK hh).potential,?_⟩
  simp only [smoothColumn,truncation_potential h hK,adjustedProduct]

end Nested
end GPAM.Six
