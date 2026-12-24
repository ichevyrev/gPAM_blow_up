module

public import GPAM.CanonicalDiagonal
public import GPAM.StripBounds

/-! # Convergence in all the model seminorms on compact time strips -/

@[expose] public section
noncomputable section

open Real Filter
namespace GPAM.Six
open Negative

/-- Hairer's local model topology in the two retained sectors on ℝ × 𝕋.
For the common translation matrices the exponent in both sectors is the
one displayed below, by degree_gap. The spatial cover is unrestricted. -/
structure StripConvergence (D : ℕ → Data) (d : Data) (β : ℝ) : Prop where
  forcing : ∀ R i ε, 0 < ε → ∀ᶠ n in atTop,
    TestedOn R (fun z => realise (D n) z (unit i) - realise d z (unit i)) (degree β i) ε
  solution : ∀ R i ε, 0 < ε → ∀ᶠ n in atTop,
    TestedOn R (fun z => positive (D n) z (unit i) - positive d z (unit i))
      (positiveDegree β i) ε
  reexpansion : ∀ R ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
    ∀ (w z : Point) i, |w.1| ≤ R → |z.1| ≤ R →
      |entry (D n).Q w z i - entry d.Q w z i| ≤
        ε * parabolicDist w.1 w.2 z.1 z.2 ^ (degree β i - degree β .driver)

variable {D : ℕ → Data} {d : Data} {β : ℝ}

theorem strip_convergence (hb : β < 2)
    (hc : ∀ n, Continuous (D n).Q.uncurry) (hd : Continuous d.Q.uncurry)
    (h : ∀ R ε : ℝ, 0 < ε → ∀ᶠ n in atTop, Osc.Compared R β ε (D n) d) :
    StripConvergence D d β := by
  constructor
  · intro R i ε hε
    filter_upwards [h R ε hε] with n hn φ hφ δ hδ hδ' z hz
    obtain ⟨S,hS,x,y,hx,hy,_,_,ha⟩ := hn
    have hz' : z.1 ≤ S := (le_abs_self z.1).trans (by linarith)
    dsimp only
    rw [hx.realise_eq hz' i,hy.realise_eq hz' i]
    exact ha.testing i φ hφ δ hδ hδ' z hz
  · intro R i ε hε
    have hp : 0 < 4 * (2 : ℝ) ^ positiveDegree β i := by positivity
    filter_upwards [h R _ (div_pos hε hp)] with n hn φ hφ δ hδ hδ' z hz
    obtain ⟨S,hS,x,y,hx,hy,hx',hy',ha⟩ := hn
    have hr := positive_error hb (div_pos hε hp) ha.potential hx' hy' i
      φ hφ δ hδ hδ' z
    rw [mul_div_cancel₀ _ hp.ne'] at hr
    let ψ := φ.rescaled hφ hδ z.1 z.2
    change |positive (D n) z (unit i) ψ - positive d z (unit i) ψ| ≤ _
    rw [hx.positive_eq hS (hc n) hx' i φ hφ hδ hδ' z hz,
      hy.positive_eq hS hd hy' i φ hφ hδ hδ' z hz]
    exact hr
  intro R ε hε
  filter_upwards [h R ε hε] with n hn w z i hw hz
  obtain ⟨S,hS,x,y,hx,hy,_,_,ha⟩ := hn
  have hw' : w.1 ≤ S := (le_abs_self w.1).trans (by linarith)
  have hz' : z.1 ≤ S := (le_abs_self z.1).trans (by linarith)
  rw [hx.entry_eq hw' hz' i,hy.entry_eq hw' hz' i]
  exact entry_error hε ha.potential w z i

theorem ModelConvergence.model_bounds (h : ModelConvergence D d β) : ModelBounds d β :=
  ⟨h.negative.integrated, h.negative.testing, h.positive_testing, h.negative.reexpansion⟩

theorem strip_bounds_limit {F f c : ℝ → ℝ} {K : Field}
    (h : RealBump F f c) (hK : Remainder K) (T R : ℝ) (hb : 1 < β) (hb' : β < 4/3) :
    StripBounds R (adjustedLimit F f c K T) β := by
  let S := max T (R+1)
  obtain ⟨L,hL,_,he⟩ := hK.cut (S-T+(log 2)⁻¹)
  have hx := limit_sameBelow F f c (T := T) (S := S) (le_max_left ..) he
  have hm := (model_convergence h hL T hb hb').model_bounds
  obtain ⟨_,_,hq⟩ := hm.potential
  exact hx.strip_bounds (le_max_right ..) (smooth_window_global h hK T).continuous
    (continuous_potential (by linarith) hq) hm

end GPAM.Six
