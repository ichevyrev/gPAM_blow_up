module

public import GPAM.WaveKernel
public import GPAM.CanonicalModel

/-! # The lift of a driver perturbed by a classical heat source -/

@[expose] public section
noncomputable section

open Real Set
open scoped ContDiff
namespace GPAM.Six
open Negative

variable {ξ C P v K : Field} {T : ℝ} {d : Data}

theorem SmoothModel.compact_fields (h : SmoothModel d ξ C K T) :
    BandKernel ξ ∧ BandKernel C := by
  let L := (log 2)⁻¹
  have he (t : ℝ) (ht : |T|+L < |t|) : t-T ∉ Icc (-(log 2)⁻¹) 0 := by
    rintro ⟨hl,hu⟩
    have hl' : 0 < L := inv_pos.mpr (log_pos one_lt_two)
    change -L ≤ t-T at hl
    exact ht.not_ge (abs_le.mpr (by constructor <;> linarith [le_abs_self T, neg_le_abs T]))
  exact ⟨⟨h.driver, fun t => (h.period t).1, |T|+L,
    fun t ht => funext fun x => (h.support t (he t ht) x).1⟩,
    ⟨h.subtraction, fun t => (h.period t).2.1, |T|+L,
    fun t ht => funext fun x => (h.support t (he t ht) x).2⟩⟩

namespace Osc

theorem scalarHeat_add (hp : ContDiff ℝ ∞ P.uncurry) (hv : BandKernel v) :
    scalarHeat (P+v) = scalarHeat P + scalarHeat v := by
  funext t x
  have ht : ContDiff ℝ ∞ (fun s => P s x) := hp.comp (contDiff_id.prodMk contDiff_const)
  have hx : ContDiff ℝ ∞ (P t) := hp.comp (contDiff_const.prodMk contDiff_id)
  have he : deriv ((P+v) t) = deriv (P t) + deriv (v t) :=
    funext fun y => deriv_add (hx.differentiable (by simp) y)
      ((hv.space t).differentiable (by simp) y)
  rw [scalarHeat, he, deriv_add
    ((contDiff_infty_iff_deriv.mp hx).2.differentiable (by simp) x)
    ((contDiff_infty_iff_deriv.mp (hv.space t)).2.differentiable (by simp) x)]
  simp only [Pi.add_apply, scalarHeat, deriv_fun_add (ht.differentiable (by simp) t)
    ((hv.time x).differentiable (by simp) t)]
  ring

/-- Adding Lv to the driver adds v to its Gaussian convolution. For the
smooth kernel remainder we can move L back onto the kernel. -/
theorem perturbed_lift (h : SmoothModel d ξ C K T) (hK : BandKernel K)
    (hv : BandKernel v) :
    CanonicalLift K (ξ + scalarHeat v)
      (canonical (ξ + scalarHeat v) (d.Q + (v - conv (scalarHeat K) v))) := by
  obtain ⟨P,hP,hp,⟨b,hb⟩,hL,hq⟩ := h.integration
  have hξ := h.compact_fields.1
  have hζ := hξ.add hv.heat
  have hr := hv.sub (conv_band hK.heat hv)
  have hw : ContDiff ℝ ∞ (P+v).uncurry := hP.add hv.smooth
  have hper (t : ℝ) : Function.Periodic ((P+v) t) (2*π) := (hp t).add (hv.periodic t)
  have he : scalarHeat (P+v) = ξ + scalarHeat v := by
    rw [scalarHeat_add hP hv, show scalarHeat P = ξ from funext fun t => funext (hL t)]
  obtain ⟨B,hB⟩ := hv.band
  obtain ⟨D,hD⟩ := hζ.band
  let a := min b (min (-B) (-D)) - 1
  have hz (t : ℝ) (ht : t ≤ a) (x : ℝ) :
      (P+v) t x = 0 ∧ (ξ + scalarHeat v) t x = 0 := by
    have h₀ : t < min b (min (-B) (-D)) := by unfold a at ht; linarith
    obtain ⟨h₁,h₂⟩ := lt_min_iff.mp h₀
    obtain ⟨h₃,h₄⟩ := lt_min_iff.mp h₂
    exact ⟨by simp [hb t h₁ x, hB t (by linarith [neg_le_abs t])],
      congrFun (hD t (by linarith [neg_le_abs t])) x⟩
  refine ⟨hζ, h.potential.add hr.smooth, fun t => (h.period t).2.2.add (hr.periodic t),
    ⟨P+v,a,hw,hper,hz,fun t x => congrFun (congrFun he t) x,?_,?_⟩,rfl⟩
  · intro t ht x
    have hf := heat_formula_from_zero hw hper (fun y => (hz a le_rfl y).1) t ht x
    rwa [he] at hf
  change d.Q + (v - conv (scalarHeat K) v) = _
  rw [conv_add hK hξ hv.heat, conv_heat hK hv, conv_eq_kernelConv hK hξ
    (T := T) (fun t ht x => (h.support t ht x).1), hq]
  abel

end Osc
end GPAM.Six
