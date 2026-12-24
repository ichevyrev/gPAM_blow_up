module

public import GPAM.DensityPacket
public import GPAM.CanonicalChange
public import GPAM.WaveLift

/-!
# The full Gaussian potential for an arbitrary compact-time periodic driver

The finite-lag formula supplies smoothness even across the first source time.
Duhamel's formula applied to the source identifies the heat operator of its
potential. This construction needs no common source band or a priori estimates.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Real Set Topology
open scoped ContDiff

namespace GPAM.Six
open Negative Osc

variable {u v : Field} {A B t : ℝ}

/-- The causal heat convolution, written in Gaussian coordinates. -/
def gaussianPotential (u : Field) (t x : ℝ) :=
  ∫ s in Ioi (0 : ℝ), ∫ z : ℝ, u (t-s) (x + 2 * √s * z) * density z

theorem gaussian_packet (hu : BandKernel u) (hb : ∀ t, B < |t| → u t = 0)
    (ht : t+B ≤ A) : gaussianPotential u t = packet A u t := by
  funext x
  rw [packet_formula hu]
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    Ioc_subset_Ioi_self (fun s hs => ?_)
  have ha : A < s := lt_of_not_ge (fun h => hs.2 ⟨hs.1,h⟩)
  simp [hb (t-s) (by linarith [neg_le_abs (t-s)])]

theorem gaussian_add (hu : BandKernel u) (hv : BandKernel v) :
    gaussianPotential (u+v) = gaussianPotential u + gaussianPotential v := by
  obtain ⟨B,hb⟩ := hu.band
  obtain ⟨D,hd⟩ := hv.band
  have hs : ∀ t, max B D < |t| → (u+v) t = 0 := by
    intro t ht
    simp [hb t (max_lt_iff.mp ht).1, hd t (max_lt_iff.mp ht).2]
  funext t
  rw [Pi.add_apply, gaussian_packet (hu.add hv) hs (le_refl (t + max B D)),
    gaussian_packet hu hb (add_le_add_right (le_max_left B D) t),
    gaussian_packet hv hd (add_le_add_right (le_max_right B D) t), packet_add hu hv]
  rfl

theorem gaussian_smooth (hu : BandKernel u) :
    ContDiff ℝ ∞ (gaussianPotential u).uncurry := by
  obtain ⟨B,hb⟩ := hu.band
  refine contDiff_iff_contDiffAt.mpr fun p => ?_
  refine (packet_band hu (p.1+1+B)).smooth.contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [continuousAt_fst.eventually (gt_mem_nhds (lt_add_one p.1))] with q hq
  exact congrFun (gaussian_packet hu hb (add_le_add_left (le_of_lt hq) _)) q.2

theorem gaussian_periodic (hu : BandKernel u) (t : ℝ) :
    Function.Periodic (gaussianPotential u t) (2*π) := by
  obtain ⟨B,hb⟩ := hu.band
  rw [gaussian_packet hu hb (le_refl (t+B))]
  exact (packet_band hu _).periodic t

theorem gaussian_past (hb : ∀ t, B < |t| → u t = 0) (ht : t < -B) :
    gaussianPotential u t = 0 := by
  funext x
  refine setIntegral_eq_zero_of_forall_eq_zero fun s hs => ?_
  have h : 0 < s := hs
  simp [hb (t-s) (by linarith [neg_le_abs (t-s)])]

/-- Duhamel gives a left inverse on smooth fields with compact support in time. -/
theorem gaussian_left (hu : BandKernel u) :
    gaussianPotential (scalarHeat u) = u := by
  obtain ⟨B,hb⟩ := hu.band
  obtain ⟨D,hd⟩ := hu.heat.band
  funext t x
  let A := max 0 (max (t+B) (t+D)) + 1
  have ha : 0 ≤ A := by unfold A; linarith [le_max_left (0:ℝ) (max (t+B) (t+D))]
  have hh : t+B < A ∧ t+D < A := by
    exact max_lt_iff.mp ((le_max_right ..).trans_lt (lt_add_one _))
  have hz : u (t-A) = 0 := hb _ (by linarith [hh.1,neg_le_abs (t-A)])
  have he := heat_formula_from_zero hu.smooth hu.periodic
    (fun y => congrFun hz y) A ha x
  rw [sub_add_cancel] at he
  let f (s : ℝ) := heatAverage s (fun y => (scalarHeat u (t-s) y : ℂ)) x
  have he' : (u t x : ℂ) = ∫ s in (0:ℝ)..A, f (A-s) := by
    rw [he]
    simp only [f, sub_sub_eq_add_sub]
    congr 1
    funext s
    rw [show t + s - A = t - A + s by ring]
  rw [intervalIntegral.integral_comp_sub_left, sub_self, sub_zero,
    intervalIntegral.integral_of_le ha] at he'
  rw [gaussian_packet hu.heat hd hh.2.le, packet_formula hu.heat]
  apply Complex.ofReal_injective
  rw [he', ← integral_complex_ofReal]
  congr 1
  funext s
  rw [← integral_complex_ofReal]
  simp only [f,heatAverage,Complex.real_smul,Complex.ofReal_mul,mul_comm (density _ : ℂ)]

/-- Differentiation commutes with the finite-lag potential. Combined with the
left inverse, this also yields the right inverse on every compact-time source. -/
theorem gaussian_heat (hu : BandKernel u) :
    scalarHeat (gaussianPotential u) = u := by
  obtain ⟨B,hb⟩ := hu.band
  obtain ⟨D,hd⟩ := hu.heat.band
  funext t x
  let A := max (t+1+B) (t+D)
  have he : (fun r => gaussianPotential u r x) =ᶠ[𝓝 t] (fun r => packet A u r x) := by
    filter_upwards [gt_mem_nhds (lt_add_one t)] with r hr
    exact congrFun (gaussian_packet hu hb ((add_le_add_left hr.le B).trans (le_max_left ..))) x
  have he' : gaussianPotential u t = packet A u t :=
    gaussian_packet hu hb ((add_le_add_left (lt_add_one _).le B).trans (le_max_left ..))
  calc
    _ = scalarHeat (packet A u) t x := by rw [scalarHeat, scalarHeat, he.deriv_eq, he']
    _ = packet A (scalarHeat u) t x := packet_heat hu A t x
    _ = u t x := by
      rw [← gaussian_packet hu.heat hd (le_max_right (t+1+B) (t+D)), gaussian_left hu]

end GPAM.Six
