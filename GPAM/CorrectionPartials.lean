module

public import GPAM.DensityGeneral
public import GPAM.EntireKernel

/-! # The smooth error in Lemma 4.2, including all mixed derivatives -/

@[expose] public section
noncomputable section

open Real Set MeasureTheory
namespace GPAM.Six.Osc
open Negative

variable {K L A u v : Field}

theorem mixed_conv (hL : BandKernel L) (hu : BandKernel u) (q : List Axis) :
    mixed q (conv L u) = conv (mixed q L) u := by
  induction q with
  | nil => rfl
  | cons a q ih =>
    cases a with
    | time =>
      rw [mixed, ih, mixed]
      exact funext fun t => funext fun x => (conv_dt (band_mixed hL q) hu t x).deriv
    | space =>
      rw [mixed, ih, mixed]
      exact funext fun t => conv_dx_eq (band_mixed hL q) hu t

private theorem mixed_sub (hu : BandKernel u) (hv : BandKernel v) (q : List Axis) :
    mixed q (u-v) = mixed q u - mixed q v := by
  induction q with
  | nil => rfl
  | cons a q ih =>
    have h := band_mixed hu q
    have h' := band_mixed hv q
    cases a with
    | time =>
      rw [mixed,ih,mixed,mixed]
      exact funext fun t => funext fun x =>
        (((h.time x).differentiable (by simp) t).hasDerivAt.sub
          ((h'.time x).differentiable (by simp) t).hasDerivAt).deriv
    | space =>
      rw [mixed,ih,mixed,mixed]
      exact funext fun t => funext fun x =>
        (((h.space t).differentiable (by simp) x).hasDerivAt.sub
          ((h'.space t).differentiable (by simp) x).hasDerivAt).deriv

private theorem mixed_heat_agree {S : ℝ} (he : ∀ s < S, L s = K s) (s : ℝ) (hs : s < S) :
    scalarHeat L s = scalarHeat K s := by
  change (mixed [.time] L - mixed [.space,.space] L) s =
    (mixed [.time] K - mixed [.space,.space] K) s
  simp only [Pi.sub_apply,mixed_agree he _ s hs]

theorem mixed_heat_conv (hK : Remainder K) (hu : BandKernel u) (q : List Axis) :
    mixed q (conv (scalarHeat K) u) =
      conv (mixed (q ++ [.time]) K - mixed (q ++ [.space,.space]) K) u := by
  obtain ⟨B,hB⟩ := hu.band
  funext t
  obtain ⟨L,hL,_,he⟩ := hK.cut (t+1+B+1)
  have he' : ∀ s < t+1+B+1, L s = K s := fun s hs => he s hs.le
  have hc : ∀ s < t+1, conv (scalarHeat L) u s = conv (scalarHeat K) u s :=
    fun s hs => conv_sameBelow hB (fun r hr =>
      mixed_heat_agree he' r (hr.trans_lt (lt_add_one _))) s hs.le
  rw [← mixed_agree hc q t (lt_add_one _),mixed_conv hL.heat hu]
  apply conv_sameBelow (S := t+1) hB _ t (lt_add_one _).le
  intro s hs
  have hl := hs.trans_lt (lt_add_one _)
  change mixed q (kernelDt L - kernelDx (kernelDx L)) s = _
  rw [mixed_sub hL.dt hL.dx.dx]
  simp only [Pi.sub_apply,← mixed_agree he' _ s hl]
  simp only [mixed_append,mixed]

end GPAM.Six.Osc
