module

public import GPAM.Holder
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Smooth curves in spatial test and Hölder norms

Use the sup norm on the normalized observations in §3. Boundedness of
the next two time derivatives yields differentiation in this norm by
the scalar mean value theorem, even for an infinite family of tests.
-/

@[expose] public section
noncomputable section

open Real Set Filter Topology
open scoped ContDiff

namespace GPAM.TimeRegular

variable {ι : Type}

/-- Normalized observations of the field as a curve in the sup norm. -/
def Smooth (u : ℝ → ι → ℝ) : Prop :=
  ∃ U : ℝ → lp (fun _ : ι => ℝ) ⊤, ContDiff ℝ ∞ U ∧ ∀ t i, U t i = u t i

private theorem slope_bound {f g : ℝ → ℝ} {M : ℝ}
    (hd : ∀ t, HasDerivAt f (g t) t) (hM : 0 ≤ M)
    (hl : ∀ t s, |g t - g s| ≤ M * |t - s|) {x y : ℝ} (h : y ≠ x) :
    |slope f x y - g x| ≤ M * |y - x| := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  have hs : ∃ t, slope f x y = g t ∧ |t - x| ≤ |y - x| := by
    rcases lt_or_gt_of_ne h with h | h
    · obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope f g h hc.continuousOn (fun s _ => hd s)
      exact ⟨t, by rw [slope_comm, slope_def_field, he], by
        rw [abs_of_neg (sub_neg.mpr ht.2), abs_of_neg (sub_neg.mpr h)]
        linarith [ht.1]⟩
    obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope f g h hc.continuousOn (fun s _ => hd s)
    exact ⟨t, by rw [slope_def_field, he], by
      rw [abs_of_pos (sub_pos.mpr ht.1), abs_of_pos (sub_pos.mpr h)]
      linarith [ht.2]⟩
  obtain ⟨t, ht, hb⟩ := hs
  rw [ht]
  exact (hl t x).trans (mul_le_mul_of_nonneg_left hb hM)

theorem smooth_sup (u : ℕ → ℝ → ι → ℝ)
    (hd : ∀ k t i, HasDerivAt (fun s => u k s i) (u (k+1) t i) t)
    (hb : ∀ k, ∃ M : ℝ, ∀ t i, |u k t i| ≤ M) :
    Smooth (u 0) := by
  choose M hM using hb
  let U (k : ℕ) (t : ℝ) : lp (fun _ : ι => ℝ) ⊤ :=
    ⟨u k t, memℓp_infty ⟨M k, by rintro _ ⟨i,rfl⟩; exact hM k t i⟩⟩
  have hdU (k : ℕ) (x : ℝ) : HasDerivAt (U k) (U (k+1) x) x := by
    rw [hasDerivAt_iff_tendsto_slope,tendsto_iff_norm_sub_tendsto_zero]
    have hlim : Tendsto (fun y => |M (k+2)| * |y-x|) (𝓝[≠] x) (𝓝 0) := by
      have hc : Continuous (fun y => |M (k+2)| * |y-x|) := by fun_prop
      simpa only [sub_self, abs_zero, mul_zero] using
        (hc.continuousAt (x := x)).tendsto.mono_left (nhdsWithin_le_nhds (s := {x}ᶜ))
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hlim
    filter_upwards [self_mem_nhdsWithin] with y hy
    refine lp.norm_le_of_forall_le (by positivity) fun i => ?_
    have hl := abs_sub_le_of_bounded_deriv (f := fun s => u (k+1) s i)
      (fun s => (hd (k+1) s i).differentiableAt)
      (B := |M (k+2)|) (fun s => by
        rw [(hd (k+1) s i).deriv]
        exact (hM (k+2) s i).trans (le_abs_self _))
    exact slope_bound (fun t => hd k t i) (abs_nonneg _) hl hy
  have hd' (k : ℕ) : Differentiable ℝ (U k) := fun x => (hdU k x).differentiableAt
  have he (k : ℕ) : iteratedDeriv k (U 0) = U k := by
    induction k with
    | zero => rw [iteratedDeriv_zero]
    | succ k ih => rw [iteratedDeriv_succ, ih]; exact funext fun x => (hdU k x).deriv
  refine ⟨U 0, contDiff_iff_iteratedDeriv.mpr ⟨?_,?_⟩, fun _ _ => rfl⟩
  · intro k _
    rw [he]
    exact (hd' k).continuous
  intro k _
  rw [he]
  exact hd' k

/-- Differentiation of a dyadic sum in the sup norm. Each derivative
has a summable majorant independent of time and the test. The limit
is identified using only its scalar values on each observation. -/
theorem smooth_series (u : ℕ → ℕ → ℝ → ι → ℝ) (v : ℝ → ι → ℝ)
    (hd : ∀ k j, 2 ≤ j → ∀ t i, HasDerivAt (fun s => u k j s i) (u (k+1) j t i) t)
    (hb : ∀ k, ∃ M : ℕ → ℝ, Summable M ∧ ∀ j, 2 ≤ j → ∀ t i, |u k j t i| ≤ M j)
    (hv : ∀ t i, Tendsto (fun n => ∑ j ∈ Finset.Icc 2 n, u 0 j t i) atTop (𝓝 (v t i))) :
    Smooth v := by
  choose M hM hm using hb
  let w (k : ℕ) (t : ℝ) (i : ι) := ∑' j : ℕ, u k (2+j) t i
  have hs (k : ℕ) : Summable (fun j => M k (2+j)) :=
    (hM k).comp_injective (add_right_injective 2)
  have hs' (k : ℕ) (t : ℝ) (i : ι) :
      HasSum (fun j : ℕ => u k (2+j) t i) (w k t i) :=
    (Summable.of_norm_bounded (hs k) (fun j => hm k _ (by omega) t i)).hasSum
  have he : v = w 0 := by
    funext t i
    have hc : Tendsto (fun n : ℕ => n + 1 - 2) atTop atTop :=
      tendsto_atTop.2 fun b => (eventually_ge_atTop (b+1)).mono fun n hn => by omega
    refine tendsto_nhds_unique (hv t i) ?_
    have ha := (hs' 0 t i).tendsto_sum_nat.comp hc
    exact ha.congr' (.of_forall fun n => by
      dsimp only [Function.comp_apply]
      rw [← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
      rfl)
  rw [he]
  refine smooth_sup w ?_ ?_
  · intro k t i
    exact hasDerivAt_tsum (g := fun j s => u k (2+j) s i)
      (g' := fun j s => u (k+1) (2+j) s i) (hs (k+1))
      (fun j s => hd k _ (by omega) s i) (fun j s => hm (k+1) _ (by omega) s i)
      (hs' k t i).summable t
  intro k
  exact ⟨_, fun t i => (hs' k t i).norm_le_of_bounded (hs k).hasSum
    (fun j => hm k _ (by omega) t i)⟩

theorem Smooth.add {u v : ℝ → ι → ℝ} (hu : Smooth u) (hv : Smooth v) : Smooth (u+v) := by
  obtain ⟨U, hU, he⟩ := hu
  obtain ⟨V, hV, hf⟩ := hv
  exact ⟨U+V, hU.add hV, fun t i => congrArg₂ (· + ·) (he t i) (hf t i)⟩

end GPAM.TimeRegular
