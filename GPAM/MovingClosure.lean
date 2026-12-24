module

public import GPAM.MovingRates
public import GPAM.MovingAmplitude
public import GPAM.MovingCorrection
public import GPAM.DensityGeneral

/-! The specific growing cutoff sequence in Lemma 4.2.
Only the background potential is localised for the multiplier estimate.
The perturbation and its smooth correction are evaluated on all times. -/
@[expose] public section
noncomputable section

open Set Real Filter MeasureTheory Topology
open scoped ContDiff
namespace GPAM.Six.Osc
open Negative

variable {A : ℕ → Field} {K ξ C : Field} {d : Data} {β κ R : ℝ}

theorem moving_potential (hK : Remainder K) (hk : BoundedPartials K)
    (hA : ∀ n : ℕ, 1 ≤ (n:ℝ) → BandKernel (A n))
    (hz : ∀ n : ℕ, 1 ≤ (n:ℝ) → ∀ t, 2*(n:ℝ) < |t| → A n t = 0)
    (hu : UniformPartials A) (hb : 1 < β) (hb' : β < 4/3) :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, 1 ≤ (n:ℝ) →
      let v := wave (A n) n
      let r := conv (scalarHeat K) v
      DerivativeBound r (B/n) ∧ ParabolicHolder (v - r) (2-β) (B * (n:ℝ)^(1-β)) := by
  obtain ⟨B,hB,h⟩ := uniform_derivatives
    (A := fun n => conv (scalarHeat K) (wave (A n) n))
    (fun n hn => global_conv_smooth hK.heat (wave_band (hA n hn) n))
    (fun _ hn => zero_lt_one.trans_le hn) (moving_correction hK hk hA hz hu)
  obtain ⟨D,hD,hd⟩ := hu.bounds hA
  have ha : 0 < 2-β := by linarith
  have ha' : 2-β < 1 := by linarith
  refine ⟨3*(2*D)+2*B,by positivity,fun n hn => ?_⟩
  have hn0 := zero_lt_one.trans_le hn
  obtain ⟨hc,hc'⟩ := h n hn
  have hu' := (hd n hn).1.holder ha.le ha'.le hD.le (hd n hn).2
  refine ⟨hc.mono (div_le_div_of_nonneg_right (by linarith) hn0.le),?_⟩
  rw [sub_eq_add_neg]
  refine ((wave_bound hu' (by positivity) ha ha' hn).add
    (hc.holder ha.le ha'.le (by positivity) hc').neg).mono ?_
  rw [show (2:ℝ)-β-1 = 1-β by ring, add_mul,show 2*(B/n) = 2*B*(n:ℝ)^(-1:ℝ) by
    rw [rpow_neg_one]; ring]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_exponent_le hn (by linarith)) (by positivity))

theorem moving_close (h : Columns d ξ C) (hK : Remainder K) (hk : BoundedPartials K)
    (hd : ∃ B : ℝ, 0 < B ∧ DerivativeBound d.Q B)
    (hA : ∀ n : ℕ, 1 ≤ (n:ℝ) → BandKernel (A n))
    (hz : ∀ n : ℕ, 1 ≤ (n:ℝ) → ∀ t, 2*(n:ℝ) < |t| → A n t = 0)
    (hu : UniformPartials A)
    (ha : ∀ n : ℕ, 1 ≤ (n:ℝ) → ∀ t, |t| ≤ (n:ℝ) → ∀ x, (A n t x)^2/2 = κ - C t x)
    (R : ℝ) (hb : 1 < β) (hb' : β < 4/3) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n in atTop,
      let v := wave (A n) n
      Close R β (B * (n:ℝ)^(1-β)) (renorm κ (canonical (ξ + scalarHeat v)
        (d.Q + (v - conv (scalarHeat K) v)))) d := by
  obtain ⟨X,hX,hx⟩ := h.driver.bounded
  obtain ⟨Y,hY,hy⟩ := hd
  obtain ⟨Z,hZ,hzB⟩ := hu []
  obtain ⟨D,hD,hd⟩ := moving_heat hA hu (by linarith : -2 ≤ -β) (by linarith)
  obtain ⟨E,hE,he⟩ := moving_scaled hA hu (by linarith : -2 ≤ 2-2*β) (by linarith)
  obtain ⟨F,hF,hf⟩ := moving_square hA hu (by linarith : -1 ≤ 2-2*β) (by linarith)
  obtain ⟨L,hL,hl⟩ := moving_potential hK hk hA hz hu hb hb'
  let B := X+Y+Z+L+1
  let G := D+E+F+L
  have hB : 0 < B := by unfold B; positivity
  have hG : 0 < G := by unfold G; positivity
  refine ⟨(25*B+1)*G,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℕ), tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (R+1))] with n hn hn'
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn0 := zero_lt_one.trans_le hn1
  obtain ⟨hr,hq⟩ := hl n hn1
  let ε := G * (n:ℝ)^(1-β)
  have hε : 0 < ε := by unfold ε; positivity
  have h₁ := (hd n hn1).mono (show D * (n:ℝ)^(1 + -β) ≤ ε from
    mul_le_mul_of_nonneg_right (by unfold G; linarith : D ≤ G) (by positivity))
  have hs : (n:ℝ)^(2-2*β) ≤ (n:ℝ)^(1-β) := rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have h₂ := (he n hn1).mono (show E * (n:ℝ)^(2-2*β) ≤ ε from
    mul_le_mul (by unfold G; linarith : E ≤ G) hs (by positivity) hG.le)
  have h₃ := (hf n hn1).mono (show F * (n:ℝ)^(2-2*β) ≤ ε from
    mul_le_mul (by unfold G; linarith : F ≤ G) hs (by positivity) hG.le)
  have hq' := hq.mono (show L * (n:ℝ)^(1-β) ≤ ε from
    mul_le_mul_of_nonneg_right (by unfold G; linarith : L ≤ G) (by positivity))
  have hv := (wave_band (hA n hn1) n).smooth.continuous
  have hw := (wave_band (hA n hn1) n).heat.smooth.continuous
  have huB : 1 ≤ B := by unfold B; linarith
  have hu' : 8*ε ≤ (25*B+1)*ε :=
    mul_le_mul_of_nonneg_right (by linarith) hε.le
  rw [mul_assoc]
  refine close_of_column_errors h hw (hv.sub hr.continuous)
    (fun t ht => ha n hn1 t (ht.trans hn'))
    (hq'.mono (by linarith)) (h₁.mono (by linarith)) ((h₁.coordinate hw).mono hu') ?_
  exact error_estimate hb hB hε h.driver.smooth.continuous hw hv (hA n hn1).smooth.continuous
    (hy.mono (by unfold B; linarith)) (hr.mono ((div_le_self hL.le hn1).trans
      (by unfold B; linarith)))
    (fun t x => (hx t x).trans (by unfold B; linarith))
    (fun t x => (hzB n hn1 t x).trans (by unfold B; linarith)) hq'.bound h₁ h₂ h₃

private theorem carrier_test {Q P : Field} (hξ : BandKernel ξ)
    (hQ : Continuous Q.uncurry) (hP : Continuous P.uncurry)
    (he : ∀ t, |t| ≤ R+1 → Q t = P t) (κ : ℝ)
    (φ : PlaneTest) (hφ : UnitTest (fun t x => φ (t,x))) {δ : ℝ}
    (hδ : 0 < δ) (hd : δ ≤ 1) (z : Point) (hz : |z.1| ≤ R) (i : Basis) :
    realise (renorm κ (canonical ξ Q)) z (unit i) (φ.rescaled hφ hδ z.1 z.2) =
    realise (renorm κ (canonical ξ P)) z (unit i) (φ.rescaled hφ hδ z.1 z.2) := by
  rw [canonical_columns hξ.smooth.continuous hQ, canonical_columns hξ.smooth.continuous hP]
  cases i with
  | driver | space => rfl
  | product =>
    have hc (X : Field) (hX : Continuous X.uncurry) :
        Continuous (columnValue ξ (fun _ _ => κ) X z .product).uncurry :=
      ((hX.sub continuous_const).mul hξ.smooth.continuous).sub continuous_const
    rw [PlaneTest.induced_rescaled (hc _ hQ),PlaneTest.induced_rescaled (hc _ hP)]
    unfold testPair
    congr 1
    funext t
    congr 1
    funext x
    by_cases ht : t ∈ Icc (z.1 - δ^2) (z.1 + δ^2)
    · have hh : |t| ≤ R+1 := abs_le.mpr (by
        obtain ⟨a,b⟩ := abs_le.mp hz
        constructor <;> nlinarith [ht.1,ht.2])
      simp only [columnValue,he t hh,he z.1 (by linarith)]
    simp only [hφ.scaledTest_time_zero hδ ht,mul_zero]

/-- The perturbed potential is an identity of fields at every time. -/
theorem perturbed_potential {v : Field} (hK : Remainder K) (hξ : BandKernel ξ)
    (hv : BandKernel v) : smoothPotential K (ξ + scalarHeat v) =
      smoothPotential K ξ + (v - conv (scalarHeat K) v) := by
  unfold smoothPotential
  rw [gaussian_add hξ hv.heat,gaussian_left hv,hK.conv_add hξ hv.heat,hK.conv_heat hv]
  abel

theorem moving_rate (hK : Remainder K) (hk : BoundedPartials K)
    (hξ : BandKernel ξ) (hC : BandKernel C)
    (hA : ∀ n : ℕ, 1 ≤ (n:ℝ) → BandKernel (A n))
    (hz : ∀ n : ℕ, 1 ≤ (n:ℝ) → ∀ t, 2*(n:ℝ) < |t| → A n t = 0)
    (hu : UniformPartials A)
    (ha : ∀ n : ℕ, 1 ≤ (n:ℝ) → ∀ t, |t| ≤ (n:ℝ) → ∀ x, (A n t x)^2/2 = κ - C t x)
    (R : ℝ) (hb : 1 < β) (hb' : β < 4/3) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n in atTop,
      let ζ := ξ + scalarHeat (wave (A n) n)
      Close R β (B * (n:ℝ)^(1-β)) (renorm κ (canonical ζ (smoothPotential K ζ)))
        (pairModel K ξ C) := by
  obtain ⟨B,hB⟩ := hξ.band
  let S := max B (R+1)
  have hr : R+1 ≤ S := le_max_right ..
  have hs : ∀ t, S < |t| → ξ t = 0 := fun t ht => hB t ((le_max_left ..).trans_lt ht)
  obtain ⟨L,hL,_,hl⟩ := hK.cut (S+S)
  let Q := packet (S+S) ξ - conv L ξ
  have hQ : BandKernel Q := (packet_band hξ _).sub (conv_band hL hξ)
  have h := smoothPair_columns hξ hC hQ.smooth
  obtain ⟨D,hD,hd⟩ := moving_close h hK hk hQ.derivativeBound hA hz hu ha R hb hb'
  refine ⟨D,hD,?_⟩
  filter_upwards [hd,eventually_ge_atTop (1:ℕ)] with n hn hn'
  let v := wave (A n) n
  let U := v - conv (scalarHeat K) v
  have hv := wave_band (hA n (by exact_mod_cast hn')) n
  have hc : Continuous U.uncurry :=
    hv.smooth.continuous.sub (global_conv_smooth hK.heat hv).continuous
  have hp : Continuous (smoothPotential K ξ).uncurry :=
    (gaussian_lift hK hξ).potential.continuous
  change Close _ _ _ (renorm κ (canonical _ (smoothPotential K (ξ+scalarHeat v)))) _
  rw [perturbed_potential hK hξ hv]
  refine ⟨?_,fun i φ hφ δ hδ h₁ z hR => ?_⟩
  · have hh : ParabolicHolder (Q + U - Q) _ _ := hn.potential
    change ParabolicHolder (smoothPotential K ξ + U - smoothPotential K ξ) _ _
    rwa [add_sub_cancel_left,← show Q+U-Q = U from add_sub_cancel_left ..]
  have he := pairModel_cut hξ hs hl C
  have he' : ∀ t, |t| ≤ R+1 → (smoothPotential K ξ + U) t = (Q+U) t := by
    intro t ht
    rw [Pi.add_apply,Pi.add_apply,canonical_cut hξ hs hl t ((le_abs_self t).trans (ht.trans hr))]
  simp only [sub_apply]
  rw [carrier_test (Q := smoothPotential K ξ + U) (P := Q+U) (hξ.add hv.heat) (hp.add hc) (hQ.smooth.continuous.add hc) he' κ φ hφ
    hδ h₁ z hR i,he.realise_eq (z := z) ((le_abs_self z.1).trans (by linarith)) i]
  exact hn.testing i φ hφ δ hδ h₁ z hR

end GPAM.Six.Osc

namespace GPAM.Six
open Negative Osc

/-- Lemma 4.2 with the prescribed sequence and the rate on each fixed
strip. At the extra index zero (irrelevant to the limit), take ζ₀ = ξ. -/
theorem canonical_density_moving {K ξ C : Field} {κ : ℝ} (hK : Remainder K)
    (hk : BoundedPartials K) (hξ : BandKernel ξ) (hC : BandKernel C)
    (hκ : ∀ t x, C t x < κ) :
    ∃ (χ : ℝ → ℝ) (ζ : ℕ → Field),
      ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ (∀ t, |t| ≤ 1 → χ t = 1) ∧
      (∀ n : ℕ, 1 ≤ n → ζ n = ξ + scalarHeat (Osc.wave (movingAmplitude χ C κ n) n)) ∧
      (∀ n, CanonicalLift K (ζ n) (canonical (ζ n) (smoothPotential K (ζ n)))) ∧
      ∀ β : ℝ, 1 < β → β < 4/3 →
        let D := fun n => renorm κ (canonical (ζ n) (smoothPotential K (ζ n)))
        (∀ R, StripBounds R (pairModel K ξ C) β ∧ ∀ n, StripBounds R (D n) β) ∧
        (∀ R, ∃ B : ℝ, 0 < B ∧ ∀ᶠ n : ℕ in atTop,
          Close R β (B * (n:ℝ)^(1-β)) (D n) (pairModel K ξ C)) ∧
        StripConvergence D (pairModel K ξ C) β := by
  obtain ⟨χ,hχ,hc,ho,ha,hu⟩ := moving_amplitude hC hκ
  let A := movingAmplitude χ C κ
  let ζ := fun n => ξ + scalarHeat (Osc.wave (A n) n)
  have hζ (n) : BandKernel (ζ n) := by
    rcases Nat.eq_zero_or_pos n with rfl|hn
    · have he : Osc.wave (A 0) 0 = 0 := by funext t x; simp [Osc.wave]
      simpa [ζ,he,show scalarHeat 0 = 0 by funext t x; simp [scalarHeat]] using hξ
    exact hξ.add (wave_band (ha n (by exact_mod_cast hn)).1 n).heat
  have hl := fun n => gaussian_lift hK (hζ n)
  refine ⟨χ,ζ,hχ,hc,ho,fun _ _ => rfl,hl,fun β hb hb' => ?_⟩
  let D := fun n => renorm κ (canonical (ζ n) (smoothPotential K (ζ n)))
  have hr (R : ℝ) : ∃ B : ℝ, 0 < B ∧ ∀ᶠ n : ℕ in atTop,
      Close R β (B * (n:ℝ)^(1-β)) (D n) (pairModel K ξ C) :=
    moving_rate (A := A) hK hk hξ hC (fun n hn => (ha n hn).1)
      (fun n hn => (ha n hn).2.1) hu (fun n hn => (ha n hn).2.2) R hb hb'
  have hp := (pairModel_columns hK hξ hC).potential.continuous
  have hd : StripConvergence D (pairModel K ξ C) β := by
    refine strip_convergence (by linarith) (fun n => (hl n).potential.continuous) hp ?_
    intro R ε he
    obtain ⟨B,hB,hb₀⟩ := hr R
    have ht : Tendsto (fun n : ℕ => 2 * (B * (n:ℝ)^(1-β))) atTop (𝓝 0) := by
      simpa only [Function.comp_def,neg_sub,mul_zero] using
        (((tendsto_rpow_neg_atTop (sub_pos.mpr hb)).comp tendsto_natCast_atTop_atTop).const_mul B
          ).const_mul 2
    filter_upwards [hb₀,ht.eventually_le_const he,eventually_gt_atTop 0] with n hn hn' hn₀
    exact ⟨R+1,le_rfl,D n,pairModel K ξ C,⟨rfl,rfl,rfl,fun _ _ => rfl⟩,
      ⟨rfl,rfl,rfl,fun _ _ => rfl⟩,(hl n).potential.continuous,hp,
      hn.mono le_rfl le_rfl (by linarith) (by positivity) hn'⟩
  exact ⟨fun R =>
    let hn := fun n => (hl n).strip_bounds κ R hb hb'
    ⟨hd.limit_bounds hn,hn⟩,hr,hd⟩

end GPAM.Six
