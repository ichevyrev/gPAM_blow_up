module

public import GPAM.WaveBasic
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Finite-lag Gaussian potential

Truncating the lag rather than the absolute time lets us differentiate the
source under a fixed integral. On every bounded observation interval the
truncation is exact once the lag exceeds the interval back to the source.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Real Set
open scoped ContDiff

namespace GPAM.Six
open Negative

variable {u v : Field}

abbrev lags (A : ℝ) : Measure (ℝ × ℝ) :=
  (volume.restrict (Ioc 0 A)).prod volume

def lagSample (u : Field) (t x : ℝ) (p : ℝ × ℝ) :=
  u (t-p.1) (x + 2 * √p.1 * p.2) * density p.2

/-- Gaussian potential truncated to positive lags at most A. -/
def packet (A : ℝ) (u : Field) (t x : ℝ) := ∫ p, lagSample u t x p ∂lags A

private theorem density_lags (A : ℝ) :
    Integrable (fun p : ℝ × ℝ => density p.2) (lags A) :=
  density_integrable.comp_snd _

private theorem lagSample_integrable (hu : BandKernel u) (A t x : ℝ) :
    Integrable (lagSample u t x) (lags A) := by
  obtain ⟨C,_,hc⟩ := hu.bounded
  exact (density_lags A).bdd_mul
    (hu.smooth.continuous.comp (show Continuous (fun p : ℝ × ℝ =>
      (t-p.1,x + 2 * √p.1 * p.2)) by fun_prop)).aestronglyMeasurable
    (ae_of_all _ fun p => hc (t-p.1) _)

private theorem lagSample_bound {C : ℝ} (hc : ∀ t x, |u t x| ≤ C) (t x : ℝ) (p : ℝ × ℝ) :
    ‖lagSample u t x p‖ ≤ C * |density p.2| := by
  rw [lagSample, norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right (hc _ _) (abs_nonneg _)

private theorem packet_continuous (hu : BandKernel u) (A : ℝ) :
    Continuous (packet A u).uncurry := by
  obtain ⟨C,_,hc⟩ := hu.bounded
  exact continuous_of_dominated (F := fun z p : ℝ × ℝ => lagSample u z.1 z.2 p)
    (fun z => (lagSample_integrable hu A _ _).aestronglyMeasurable)
    (fun z => ae_of_all _ fun p => lagSample_bound hc z.1 z.2 p)
    ((density_lags A).abs.const_mul C) (ae_of_all _ fun p =>
      (hu.smooth.continuous.comp (show Continuous (fun z : ℝ × ℝ =>
        (z.1-p.1,z.2 + 2 * √p.1 * p.2)) by fun_prop)).mul continuous_const)

private theorem packet_deriv (hu : BandKernel u) (hv : BandKernel v) (A : ℝ)
    (a b : ℝ → ℝ)
    (hd : ∀ r y z, HasDerivAt (fun w => u (a w - r) (b w + y)) (v (a z - r) (b z + y)) z)
    (z : ℝ) : HasDerivAt (fun w => packet A u (a w) (b w)) (packet A v (a z) (b z)) z := by
  obtain ⟨C,_,hc⟩ := hv.bounded
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun w => lagSample u (a w) (b w)) (F' := fun w => lagSample v (a w) (b w))
    (s := univ) (x₀ := z) univ_mem (Eventually.of_forall fun w =>
      (lagSample_integrable hu A (a w) (b w)).aestronglyMeasurable)
    (lagSample_integrable hu A (a z) (b z))
    (lagSample_integrable hv A (a z) (b z)).aestronglyMeasurable
    (ae_of_all _ fun p w _ => lagSample_bound hc (a w) (b w) p) ((density_lags A).abs.const_mul C)
    (ae_of_all _ fun p w _ => (hd p.1 (2 * √p.1 * p.2) w).mul_const _)).2

private theorem packet_dt (hu : BandKernel u) (A t x : ℝ) :
    HasDerivAt (fun s => packet A u s x) (packet A (kernelDt u) t x) t := by
  refine packet_deriv hu hu.dt A id (fun _ => x) (fun r y z => ?_) t
  simpa only [Function.comp_def, mul_one] using!
    ((hu.time (x+y)).differentiable (by simp) (z-r)).hasDerivAt.comp z
      ((hasDerivAt_id' z).sub_const r)

private theorem packet_dx (hu : BandKernel u) (A t x : ℝ) :
    HasDerivAt (packet A u t) (packet A (kernelDx u) t x) x := by
  refine packet_deriv hu hu.dx A (fun _ => t) id (fun r y z => ?_) x
  simpa only [Function.comp_def, mul_one] using!
    ((hu.space (t-r)).differentiable (by simp) (z+y)).hasDerivAt.comp z
      ((hasDerivAt_id' z).add_const y)

private def dt : ℝ →L[ℝ] (ℝ × ℝ →L[ℝ] ℝ) :=
  ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) ℝ (ContinuousLinearMap.fst ℝ ℝ ℝ)

private def dx : ℝ →L[ℝ] (ℝ × ℝ →L[ℝ] ℝ) :=
  ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) ℝ (ContinuousLinearMap.snd ℝ ℝ ℝ)

private theorem packet_joint (hu : BandKernel u) (A : ℝ) (z : ℝ × ℝ) :
    HasFDerivAt (packet A u).uncurry
      (dt (packet A (kernelDt u) z.1 z.2) + dx (packet A (kernelDx u) z.1 z.2)) z :=
  (hasStrictFDerivAt_uncurry_coprod (f := packet A u) (u := z)
    (f₁ := fun t x => ContinuousLinearMap.toSpanSingleton ℝ (packet A (kernelDt u) t x))
    (f₂ := fun t x => ContinuousLinearMap.toSpanSingleton ℝ (packet A (kernelDx u) t x))
    (Eventually.of_forall fun p => (packet_dt hu A p.1 p.2).hasFDerivAt)
    (Eventually.of_forall fun p => (packet_dx hu A p.1 p.2).hasFDerivAt)
    ((ContinuousLinearMap.toSpanSingletonLIE ℝ ℝ).continuous.comp
      (packet_continuous hu.dt A)).continuousAt
    ((ContinuousLinearMap.toSpanSingletonLIE ℝ ℝ).continuous.comp
      (packet_continuous hu.dx A)).continuousAt).hasFDerivAt

private theorem packet_smooth (hu : BandKernel u) (A : ℝ) :
    ContDiff ℝ ∞ (packet A u).uncurry := by
  refine contDiff_infty.mpr fun n => ?_
  induction n generalizing u with
  | zero => simpa only [Nat.cast_zero, contDiff_zero] using packet_continuous hu A
  | succ n ih =>
    have hd : fderiv ℝ (packet A u).uncurry =
        dt ∘ (packet A (kernelDt u)).uncurry + dx ∘ (packet A (kernelDx u)).uncurry :=
      funext fun z => (packet_joint hu A z).fderiv
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv, hd]
    exact ⟨fun z => (packet_joint hu A z).differentiableAt, by simp,
      (dt.contDiff.comp (ih hu.dt)).add (dx.contDiff.comp (ih hu.dx))⟩

theorem packet_formula (hu : BandKernel u) (A t x : ℝ) :
    packet A u t x = ∫ s in Ioc 0 A, ∫ z : ℝ, u (t-s) (x + 2 * √s * z) * density z :=
  integral_prod _ (lagSample_integrable hu A t x)

theorem packet_add (hu : BandKernel u) (hv : BandKernel v) (A : ℝ) :
    packet A (u+v) = packet A u + packet A v := by
  funext t x
  simpa only [packet, lagSample, Pi.add_apply, add_mul] using!
    integral_add (lagSample_integrable hu A t x) (lagSample_integrable hv A t x)

theorem packet_band (hu : BandKernel u) (A : ℝ) : BandKernel (packet A u) := by
  refine ⟨packet_smooth hu A, fun t x => ?_, ?_⟩
  · simp only [packet, lagSample, add_right_comm x (2*π), hu.periodic _ _]
  obtain ⟨B,hB⟩ := hu.band
  refine ⟨B + |A|, fun t ht => funext fun x => ?_⟩
  rw [packet_formula hu]
  refine setIntegral_eq_zero_of_forall_eq_zero fun s hs => ?_
  have h : B < |t-s| := by
    linarith [hs.2,abs_sub_abs_le_abs_sub t s,abs_of_pos hs.1,le_abs_self A]
  simp [hB _ h]

theorem packet_heat (hu : BandKernel u) (A t x : ℝ) :
    scalarHeat (packet A u) t x = packet A (scalarHeat u) t x := by
  have he : deriv (packet A u t) = packet A (kernelDx u) t :=
    funext fun x => (packet_dx hu A t x).deriv
  rw [scalarHeat, (packet_dt hu A t x).deriv, he, (packet_dx hu.dx A t x).deriv]
  unfold packet
  rw [← integral_sub (lagSample_integrable hu.dt A t x) (lagSample_integrable hu.dx.dx A t x)]
  simp only [lagSample,scalarHeat,kernelDt,kernelDx,sub_mul]

end GPAM.Six
