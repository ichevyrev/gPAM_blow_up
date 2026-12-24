module

public import GPAM.Projected
public import GPAM.WindowUnique

/-!
# Maximal lifetime for the projected fixed point

Each smooth restriction determines its own driver and subtraction. Even
a candidate which satisfies the equation only on the earlier smooth
windows cannot have the modelled bounds through the explosion time.
-/

@[expose] public section
noncomputable section

open Set Real Filter Topology
open scoped ContDiff
namespace GPAM.Six
open Negative

variable {F f c : ℝ → ℝ} {β γ η T S : ℝ} {d : Data} {ξ C K : Field}
  {U V : Jet} {g : ℂ → ℂ} {a : ℝ → ℂ}

/-- A fixed point on a smooth window of the given model. The auxiliary
smooth presentation is unique there by SmoothWindow.unique. -/
def Solves (d : Data) (g : ℂ → ℂ) (a : ℝ → ℂ) (β γ η T : ℝ) (U : Jet) : Prop :=
  ∃ ξ C, Solution d ξ C g a β γ η T U

theorem Solves.mild (h : Solves d g a β γ η T U) (hr : Range β γ η)
    (hd : SmoothWindow d ξ C T) : Mild U.u T a (reaction ξ C g U.u) := by
  obtain ⟨ξ',C',hU⟩ := h
  apply (hU.mild hr).restrict_source le_rfl
  intro t ht
  obtain ⟨he,hc⟩ := hU.window.unique hd t ht.2
  funext x
  rw [reaction,reaction,he,hc]

theorem Solves.agree_lift (h : Solves d g a β γ η T U) {u : State}
    (hu : ∀ t ∈ Ico 0 T, U.u t = u t) : Agree U (lift d.Q g u) T := by
  obtain ⟨_,_,hU⟩ := h
  exact hU.agree_lift hu

/-- Existence up to T, uniqueness on each restriction, and a stronger
obstruction than failure of the equation after T. Only a weighted bound
is asked for on a larger cylinder. -/
structure MaximalAt (d : Data) (g : ℂ → ℂ) (a : ℝ → ℂ) (β γ η T : ℝ) (U : Jet) : Prop where
  solution : Solves d g a β γ η T U
  unique : ∀ S ≤ T, ∀ V, Solves d g a β γ η S V → Agree V U S
  no_extension : ∀ L > T, ¬ ∃ V, Modelled V d.Q β γ η L ∧
    ∀ S ∈ Ioo 0 T, Solves d g a β γ η S V

theorem MaximalAt.no_continuous_extension (h : MaximalAt d g a β γ η T U)
    (hT : 0 < T) (hex : ∀ M : ℝ, ∀ᶠ t in 𝓝[<] T, ∀ x, M < ‖U.u t x‖)
    (x : ℝ) (hv : ∀ S ∈ Ioo 0 T, Solves d g a β γ η S V) :
    ¬ ContinuousWithinAt (fun t => V.u t x) (Iio T) T := by
  intro he
  have hb := he.norm.eventually (gt_mem_nhds (lt_add_one ‖V.u T x‖))
  obtain ⟨t,ht,ht',ht''⟩ := ((show ∀ᶠ t in 𝓝[<] T, t ∈ Ioo 0 T from Ioo_mem_nhdsLT hT).and
    ((hex (‖V.u T x‖+1)).and hb)).exists
  obtain ⟨S,hs,hS⟩ := exists_between ht.2
  have heq := (h.unique S hS.le V (hv S ⟨ht.1.trans hs,hS⟩)).1 t ⟨ht.1.le,hs⟩
  exact (ht' x).not_ge (by simpa only [heq] using (show ‖V.u t x‖ < ‖V.u T x‖+1 from ht'').le)

theorem maximal_lift (h : ClassicalBlowup F f c T g) (hr : Range β γ η)
    (hd : SmoothWindow d (noise f T) (counterterm c T) T) :
    MaximalAt d g (profile f T 0) β γ η T (lift d.Q g (profile f T)) := by
  have hu (S : ℝ) (hS : S ≤ T) (V : Jet) (hv : Solves d g (profile f T 0) β γ η S V) :
      Agree V (lift d.Q g (profile f T)) S :=
    hv.agree_lift (h.mild_unique hS (hv.mild hr (hd.restrict hS)))
  refine ⟨⟨_,_,lift_solution hr hd h.smooth h.smooth_profile h.mild⟩, hu, ?_⟩
  rintro L hL ⟨V,hV,hv⟩
  obtain ⟨B,_,hb⟩ := hV T hL 1
  obtain ⟨t,ht,hex⟩ := ((show ∀ᶠ t in 𝓝[<] T, t ∈ Ioo 0 T from Ioo_mem_nhdsLT h.time_pos).and (h.explosion B)).exists
  obtain ⟨S,hs,hS⟩ := exists_between ht.2
  have he : V.u t = profile f T t :=
    (hu S hS.le V (hv S ⟨ht.1.trans hs,hS⟩)).1 t ⟨ht.1.le,hs⟩
  have hbound := (hb.size t ⟨ht.1,ht.2.le⟩ 0 (by constructor <;> norm_num)).1
  rw [he] at hbound
  exact (hex 0).not_ge hbound

end GPAM.Six
