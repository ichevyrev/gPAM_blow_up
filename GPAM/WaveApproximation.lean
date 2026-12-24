module

public import GPAM.WaveLift
public import GPAM.WaveLocal
public import GPAM.WaveHeat
import GPAM.UniformDeriv

/-! # Approximation at a fixed grading on a compact strip -/

@[expose] public section
noncomputable section

open Real Filter Set Topology
namespace GPAM.Six.Osc
open Negative

variable {ξ A C K : Field} {T R β ε κ : ℝ} {d : Data}

theorem correction_small (hK : BandKernel K) (hA : BandKernel A)
    (hb : 1 < β) (hb' : β < 4/3) (he : 0 < ε) :
    ∀ᶠ n in atTop,
      let r := conv (scalarHeat K) (wave A n)
      DerivativeBound r ε ∧ ParabolicHolder (wave A n - r) (2-β) ε := by
  obtain ⟨B,hB,h⟩ := conv_bounds hK.heat
  have ha : 0 < 2-β := by linarith
  have ha' : 2-β < 1 := by linarith
  have ht : 0 < ε/4 := by positivity
  filter_upwards [wave_holder hA ha ha' ht, wave_holder hA ha ha' (div_pos ht hB)]
    with n hn hm
  obtain ⟨hd,hbnd⟩ := h (wave_band hA n) (div_pos ht hB) hm.bound
  rw [mul_div_cancel₀ _ hB.ne'] at hd
  simp only [mul_div_cancel₀ _ hB.ne'] at hbnd
  refine ⟨hd.mono (by linarith), ?_⟩
  rw [sub_eq_add_neg]
  exact (hn.add (hd.holder ha.le ha'.le ht.le hbnd).neg).mono (by linarith)

theorem close_wave_columns (h : Columns d ξ C) (hK : BandKernel K)
    (hd : ∃ B : ℝ, 0 < B ∧ DerivativeBound d.Q B)
    (hA : BandKernel A) (ha : ∀ t, |t| ≤ R+1 → ∀ x, (A t x)^2/2 = κ - C t x)
    (hb : 1 < β) (hb' : β < 4/3) (he : 0 < ε) :
    ∀ᶠ n in atTop,
      let v := wave A n
      Close R β ε (renorm κ (canonical (ξ + scalarHeat v)
        (d.Q + (v - conv (scalarHeat K) v)))) d := by
  obtain ⟨X,hX,hx⟩ := h.driver.bounded
  obtain ⟨Y,hY,hy⟩ := hd
  obtain ⟨Z,hZ,hz⟩ := hA.bounded
  let B := X+Y+Z+1
  have hB : 0 < B := by unfold B; positivity
  let η := min 1 (ε / (25*B+1))
  have hη : 0 < η := by unfold η; positivity
  have hη' : (25*B+1)*η ≤ ε := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp (min_le_right ..)
  have hl : η ≤ B := (min_le_left ..).trans (by unfold B; linarith)
  have hle : η ≤ ε := (le_mul_of_one_le_left hη.le
    (by linarith : 1 ≤ 25*B+1)).trans hη'
  filter_upwards [small_heat hA hb hb' (show 0 < ε/8 by positivity),
    small_heat hA hb hb' hη, small_scaled_heat hA hb hb' hη,
    small_square hA hb hb' hη, correction_small hK hA hb hb' hη] with n hc h₁ h₂ h₃ hr
  obtain ⟨hr,hq⟩ := hr
  have hv := (wave_band hA n).smooth.continuous
  have hw := (wave_band hA n).heat.smooth.continuous
  refine close_of_column_errors h hw (hv.sub hr.continuous) ha (hq.mono hle) (h₁.mono hle)
    ((hc.coordinate hw).mono (by linarith)) ?_
  exact (error_estimate hb hB hη h.driver.smooth.continuous hw hv hA.smooth.continuous
    (hy.mono (by unfold B; linarith)) (hr.mono hl)
    (fun t x => (hx t x).trans (by unfold B; linarith))
    (fun t x => (hz t x).trans (by unfold B; linarith)) hq.bound h₁ h₂ h₃).mono hη'

theorem close_wave (h : SmoothModel d ξ C K T) (hK : BandKernel K)
    (hd : ∃ B : ℝ, 0 < B ∧ DerivativeBound d.Q B)
    (hA : BandKernel A) (ha : ∀ t, |t| ≤ R+1 → ∀ x, (A t x)^2/2 = κ - C t x)
    (hb : 1 < β) (hb' : β < 4/3) (he : 0 < ε) :
    ∀ᶠ n in atTop,
      let v := wave A n
      Close R β ε (renorm κ (canonical (ξ + scalarHeat v)
        (d.Q + (v - conv (scalarHeat K) v)))) d :=
  close_wave_columns (C := C) (ξ := ξ)
    ⟨h.compact_fields.1,h.compact_fields.2,h.potential,h.columns⟩ hK hd hA ha hb hb' he

theorem heat_support {v : Field} {D : ℝ} (hz : ∀ t, D < |t| → v t = 0)
    (t : ℝ) (ht : D < |t|) : scalarHeat v t = 0 := by
  funext x
  have he : (fun s => v s x) =ᶠ[𝓝 t] (fun _ => 0) := by
    filter_upwards [continuous_abs.continuousAt.eventually (lt_mem_nhds ht)] with s hs
    simp [hz s hs]
  simp [scalarHeat,he.deriv_eq,hz t ht]

/-- Fixed-strip version of Lemma 4.2. The support bound is chosen before
the frequency and does not depend on the heat kernel. -/
theorem approximate (h : SmoothModel d ξ C K T) (hK : BandKernel K)
    (hd : ∃ B : ℝ, 0 < B ∧ DerivativeBound d.Q B) (hκ : ∀ t x, C t x < κ)
    (R : ℝ) (hb : 1 < β) (hb' : β < 4/3) (he : 0 < ε) :
    ∃ ζ e, CanonicalLift K ζ e ∧ Close R β ε (renorm κ e) d ∧
      ∀ t, |T| + (log 2)⁻¹ + |R| + 2 < |t| → ζ t = 0 := by
  obtain ⟨A,hA,hz,ha⟩ := amplitude h.compact_fields.2 hκ R
  obtain ⟨n,hn⟩ := (close_wave h hK hd hA ha hb hb' he).exists
  refine ⟨_,_,perturbed_lift h hK (wave_band hA n), hn, ?_⟩
  intro t ht
  have hl := inv_pos.mpr (log_pos one_lt_two)
  have hnot : t-T ∉ Icc (-(log 2)⁻¹) 0 := by
    rintro ⟨ha',hb''⟩
    exact ht.not_ge (abs_le.mpr (by
      constructor <;> linarith [le_abs_self T, neg_le_abs T,abs_nonneg R]))
  have hv : ∀ s, |R|+2 < |s| → wave A n s = 0 := by
    intro s hs
    funext x
    simp [wave,hz s hs]
  have hw := heat_support hv t (by linarith [abs_nonneg T])
  funext x
  simp [hw, (h.support t hnot x).1]

end GPAM.Six.Osc
