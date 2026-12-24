module

public import GPAM.MovingClosure

/-! The centred product in Lemma 4.2 on individual spatial slices.
At the two endpoint exponents we get a constant and 1/(nλ).
Taking the better bound gives the rational envelope in the proof. -/

@[expose] public section
noncomputable section

open Real Filter MeasureTheory
namespace GPAM.Six.Osc
open Negative

variable {ξ Q v r b A : Field} {X Y V D E F L p κ : ℝ}

/-- The difference of the two product columns, with the spatial
subtraction and the scaled test both centred at y. -/
def sliceError (ζ P ξ Q C : Field) (κ t y : ℝ) : ℝ → ℝ := fun x =>
  (P t x - P t y) * ζ t x - κ - ((Q t x - Q t y) * ξ t x - C t x)

private theorem slice_order {n : ℝ} (hn : 1 ≤ n) (hp : -1 ≤ p) (hp' : p ≤ 0)
    (hξ : Continuous ξ.uncurry) (hv : Continuous v.uncurry) (hb : Continuous b.uncurry)
    (hA : Continuous A.uncurry)
    (hx : ∀ t x, |ξ t x| ≤ X) (hX : 0 < X)
    (hy : DerivativeBound Q Y) (hY : 0 < Y)
    (hw : ∀ t x, |v t x| ≤ V / n) (hV : 0 < V)
    (hr : DerivativeBound r (L/n)) (hs : ∀ t x, |r t x| ≤ L / n) (hL : 0 < L)
    (hd : SpatialBound b (-(1-p)) (D * n^p))
    (he : SpatialBound b p (E * n^(1+p)))
    (hf : SpatialBound (fun t x => v t x * b t x - (A t x)^2/2) p (F * n^p))
    (C : Field) (t : ℝ) (ha : ∀ x, (A t x)^2/2 = κ - C t x)
    {φ : ℝ → ℝ} (hφ : UnitSlice φ) {δ : ℝ} (hδ : 0 < δ) (h₁ : δ ≤ 1) (y : ℝ) :
    |spatialPair (sliceError (ξ+b) (Q+(v-r)) ξ Q C κ t y) φ δ y| ≤
      (8*Y*D + 8*L*D + V*E + F + 4*(V+L)*X) * (n*δ)^p := by
  have hn0 := zero_lt_one.trans_le hn
  let P (u : Field) : Field := fun s x => (u s x - u t y) * b s x
  let W : Field := fun s x => v t y * b s x
  let H : Field := fun s x => v s x * b s x - (A s x)^2/2
  let J : Field := fun s x => ((v s x - r s x) - (v t y - r t y)) * ξ s x
  have cp (u : Field) (hu : Continuous u.uncurry) : Continuous (P u).uncurry :=
    (hu.sub continuous_const).mul hb
  have cw : Continuous W.uncurry := hb.const_mul _
  have ch : Continuous H.uncurry := (hv.mul hb).sub ((hA.pow 2).div_const 2)
  have cj : Continuous J.uncurry :=
    ((hv.sub hr.continuous).sub continuous_const).mul hξ
  have eq : sliceError (ξ+b) (Q+(v-r)) ξ Q C κ t y = ((P Q - P r) - (W - (H - -J))) t := by
    funext x
    simp only [sliceError, P, W, H, J, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, ha]
    ring
  have hinc (u : Field) {B : ℝ} (hB : 0 < B) (h : DerivativeBound u B) :
      |spatialPair (P u t) φ δ y| ≤ 8*B*D*(n*δ)^p := by
    refine (spatial_increment_sharp hd h hB t hφ hδ h₁ y).trans_eq ?_
    rw [show (1:ℝ)-(1-p) = p by ring, mul_rpow hn0.le hδ.le]
    ring
  have hw' : |spatialPair (W t) φ δ y| ≤ V*E*(n*δ)^p := by
    have heq : spatialPair (W t) φ δ y = v t y * spatialPair (b t) φ δ y := by
      simp only [W,spatialPair,mul_assoc,integral_const_mul]
    rw [heq,abs_mul]
    refine (mul_le_mul (hw t y) (he t φ hφ δ hδ h₁ y) (abs_nonneg _) (by positivity)).trans_eq ?_
    rw [rpow_add hn0,rpow_one,mul_rpow hn0.le hδ.le]
    field_simp
  have hj : |spatialPair ((-J) t) φ δ y| ≤ 4*(V+L)*X*(n*δ)^p := by
    have hj₀ : ∀ s x, |(-J) s x| ≤ (2*((V+L)/n))*X := by
      intro s x
      have hh (s x : ℝ) : |v s x - r s x| ≤ (V+L)/n := by
        rw [add_div]
        exact (abs_sub ..).trans (add_le_add (hw s x) (hs s x))
      simp only [J,Pi.neg_apply,abs_neg,abs_mul]
      exact mul_le_mul ((abs_sub ..).trans (by rw [two_mul]; exact add_le_add (hh _ _) (hh _ _)))
        (hx _ _) (abs_nonneg _) (by positivity)
    have ht := spatial_of_bound (by positivity) hj₀ t φ hφ δ hδ h₁ y
    rw [rpow_zero,mul_one] at ht
    have small : n^(-1:ℝ) ≤ (n*δ)^p :=
      (rpow_le_rpow_of_exponent_le hn hp).trans
        (rpow_le_rpow_of_nonpos (mul_pos hn0 hδ) (mul_le_of_le_one_right hn0.le h₁) hp')
    refine ht.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left small (by positivity)))
    rw [rpow_neg_one]
    ring
  have hh : |spatialPair (H t) φ δ y| ≤ F*(n*δ)^p := by
    rw [mul_rpow hn0.le hδ.le, ← mul_assoc]
    exact hf t φ hφ δ hδ h₁ y
  have sub (f g : Field) (hf : Continuous f.uncurry) (hg : Continuous g.uncurry) :
      |spatialPair ((f-g) t) φ δ y| ≤ |spatialPair (f t) φ δ y| + |spatialPair (g t) φ δ y| := by
    rw [spatialPair_sub hf hg hφ hδ]
    exact abs_sub ..
  have hr' := hr.mono (div_le_self hL.le hn)
  have h₀ := (sub (P Q) (P r) (cp Q hy.continuous) (cp r hr.continuous)).trans
    (add_le_add (hinc Q hY hy) (hinc r hL hr'))
  have h₁' := (sub H (-J) ch cj.neg).trans (add_le_add hh hj)
  have h₂ := (sub W (H - -J) cw (ch.sub cj.neg)).trans (add_le_add hw' h₁')
  rw [eq]
  refine ((sub (P Q - P r) (W - (H - -J)) ((cp Q hy.continuous).sub (cp r hr.continuous))
    (cw.sub (ch.sub cj.neg))).trans (add_le_add h₀ h₂)).trans_eq ?_
  ring

variable {K C : Field} {a : ℕ → Field}
    (hK : Remainder K) (hk : BoundedPartials K) (hξ : BandKernel ξ)
    (ha : ∀ n : ℕ, 1 ≤ (n:ℝ) → BandKernel (a n))
    (hz : ∀ n : ℕ, 1 ≤ (n:ℝ) → ∀ t, 2*(n:ℝ) < |t| → a n t = 0)
    (hu : UniformPartials a)
    (he : ∀ n : ℕ, 1 ≤ (n:ℝ) → ∀ t, |t| ≤ (n:ℝ) → ∀ x, (a n t x)^2/2 = κ - C t x)
include hK hk hξ ha hz hu he

/-- All orders between the two spatial endpoints, including 2−2β.
The time restriction applies only to the base point of this spatial test. -/
theorem moving_product_order (R : ℝ) (hp : -1 ≤ p) (hp' : p ≤ 0) :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, 1 ≤ (n:ℝ) → R ≤ (n:ℝ) →
      let ζ := ξ + scalarHeat (wave (a n) n)
      ∀ t, |t| ≤ R → ∀ φ, UnitSlice φ → ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ y,
        |spatialPair (sliceError ζ (smoothPotential K ζ) ξ (smoothPotential K ξ) C κ t y) φ δ y| ≤
          B * (n*δ)^p := by
  obtain ⟨B,hB⟩ := hξ.band
  let S := max B R
  have hs : ∀ t, S < |t| → ξ t = 0 := fun t ht => hB t ((le_max_left ..).trans_lt ht)
  obtain ⟨M,hM,_,hm⟩ := hK.cut (S+S)
  let U := packet (S+S) ξ - conv M ξ
  have hU : BandKernel U := (packet_band hξ _).sub (conv_band hM hξ)
  obtain ⟨Y,hY,hy⟩ := hU.derivativeBound
  obtain ⟨X,hX,hx⟩ := hξ.bounded
  obtain ⟨D,hD,hd⟩ := moving_heat_spatial ha hu (by linarith : -2 ≤ -(1-p)) (by linarith)
  obtain ⟨E,hE,he'⟩ := moving_heat_spatial ha hu (by linarith : -2 ≤ p) hp'
  obtain ⟨F,hF,hf⟩ := moving_square_spatial ha hu hp hp'
  obtain ⟨V,hV,hw⟩ := moving_sup hu
  obtain ⟨L,hL,hl⟩ := uniform_derivatives
    (A := fun n => conv (scalarHeat K) (wave (a n) n))
    (fun n hn => global_conv_smooth hK.heat (wave_band (ha n hn) n))
    (fun _ hn => zero_lt_one.trans_le hn) (moving_correction hK hk ha hz hu)
  refine ⟨8*Y*D + 8*L*D + V*E + F + 4*(V+L)*X,by positivity,?_⟩
  intro n hn hr ζ t ht φ hφ δ hδ h₁ y
  have hv := wave_band (ha n hn) n
  have hd' := hd n hn
  rw [show (1:ℝ) + -(1-p) = p by ring] at hd'
  have eq : smoothPotential K ξ t = U t :=
    canonical_cut hξ hs hm t ((le_abs_self t).trans (ht.trans (le_max_right ..)))
  have h := slice_order hn hp hp' hξ.smooth.continuous hv.smooth.continuous hv.heat.smooth.continuous
    (ha n hn).smooth.continuous hx hX hy hY (hw n hn) hV (hl n hn).1 (hl n hn).2 hL
    hd' (he' n hn) (hf n hn) C t (he n hn t (ht.trans hr)) hφ hδ h₁ y
  have heq : sliceError ζ (smoothPotential K ζ) ξ (smoothPotential K ξ) C κ t y =
      sliceError ζ (U+(wave (a n) n - conv (scalarHeat K) (wave (a n) n))) ξ U C κ t y := by
    funext x
    simp only [ζ,perturbed_potential hK hξ hv,sliceError,Pi.add_apply,eq]
  rw [heq]
  exact h

/-- The spatial envelope from Lemma 4.2. The remainder of size 1/n is
absorbed using λ ≤ 1. -/
theorem moving_product_envelope (R : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, 1 ≤ (n:ℝ) → R ≤ (n:ℝ) →
      let ζ := ξ + scalarHeat (wave (a n) n)
      ∀ t, |t| ≤ R → ∀ φ, UnitSlice φ → ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ y,
        |spatialPair (sliceError ζ (smoothPotential K ζ) ξ (smoothPotential K ξ) C κ t y) φ δ y| ≤
          B / (1 + n*δ) := by
  obtain ⟨B,hB,hb⟩ := moving_product_order hK hk hξ ha hz hu he R (by norm_num : (-1:ℝ) ≤ 0) le_rfl
  obtain ⟨D,hD,hd⟩ := moving_product_order hK hk hξ ha hz hu he R le_rfl (by norm_num : (-1:ℝ) ≤ 0)
  refine ⟨B+D,by positivity,?_⟩
  intro n hn hr ζ t ht φ hφ δ hδ h₁ y
  have hm := hb n hn hr t ht φ hφ δ hδ h₁ y
  have hl := hd n hn hr t ht φ hφ δ hδ h₁ y
  have hn0 := zero_lt_one.trans_le hn
  rw [rpow_zero,mul_one] at hm
  rw [rpow_neg_one,← div_eq_mul_inv,le_div_iff₀ (by positivity)] at hl
  rw [le_div_iff₀ (by positivity),mul_add,mul_one]
  exact add_le_add hm hl

end GPAM.Six.Osc
