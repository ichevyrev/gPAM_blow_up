module

public import GPAM.Duhamel
public import GPAM.MildUnique
public import GPAM.Example

/-!
# The maximal continuous mild solution on the smooth past

A candidate may be merely continuous. The pointwise lift is used only
through the diagonal forcing and the two lowest coefficients. The slope
input can be arbitrary for the uniqueness implication.
-/

public section
noncomputable section

open Set Real Filter Topology
namespace GPAM

variable {u : ℝ → ℝ → ℂ} {a : ℝ → ℂ} {S T : ℝ}

theorem Mild.restrict_source {f h : ℝ → ℝ → ℂ} (hu : Mild u T a f)
    (hS : S ≤ T) (he : ∀ t ∈ Ioo 0 S, f t = h t) : Mild u S a h := by
  refine ⟨hu.continuous.mono (fun _ hp => ⟨hp.1, hp.2.trans_le hS⟩),
    fun t ht => hu.periodic t ⟨ht.1,ht.2.trans_le hS⟩, ?_⟩
  intro t ht x
  rw [hu.duhamel t ⟨ht.1,ht.2.trans_le hS⟩ x]
  apply congrArg (_ + ·)
  apply intervalIntegral.integral_congr_uIoo
  rw [uIoo_of_le ht.1]
  intro s hs
  dsimp only
  rw [he s ⟨hs.1, hs.2.trans ht.2⟩]

namespace ClassicalBlowup

variable {F f c : ℝ → ℝ} {g : ℂ → ℂ} (h : ClassicalBlowup F f c T g)
include h

theorem mild : Mild (profile f T) T (profile f T 0)
    (reaction (noise f T) (counterterm c T) g (profile f T)) :=
  (smooth_mild h.smooth_profile h.periodic).restrict_source le_rfl fun t ht =>
    funext (h.renormalised t ⟨ht.1.le,ht.2⟩)

/-- Mild uniqueness, without any assumed time or spatial differentiability. -/
theorem mild_unique (hS : S ≤ T)
    (hu : Mild u S (profile f T 0) (reaction (noise f T) (counterterm c T) g u)) :
    ∀ t ∈ Ico 0 S, u t = profile f T t := by
  have ha : {z : ℝ × ℝ | z.1 ∈ Ico 0 S} ⊆ {z | z.1 < T} :=
    fun _ hz => hz.2.trans_le hS
  exact hu.unique (h.mild.restrict_source hS (fun _ _ => rfl))
    (h.smooth_noise.continuousOn.mono ha) (h.smooth_subtraction.continuousOn.mono ha)
    (fun t _ => h.periodic_noise t) (fun t _ => counterterm_periodic c T t)
    (h.smooth.of_le (by simp))

/-- A continuation would induce mild solutions on all earlier intervals.
Continuity at even one angle from the left already contradicts this. -/
theorem no_mild_extension (x : ℝ)
    (hu : ∀ S ∈ Ioo 0 T, Mild u S (profile f T 0)
      (reaction (noise f T) (counterterm c T) g u))
    (hc : ContinuousWithinAt (fun t => u t x) (Iio T) T) : False := by
  apply h.maximal x
  refine ⟨_,hc,?_⟩
  filter_upwards [Ioo_mem_nhdsLT h.time_pos] with t ht
  obtain ⟨S,htS,hST⟩ := exists_between ht.2
  exact congrFun (h.mild_unique hST.le (hu S ⟨ht.1.trans htS,hST⟩) t ⟨ht.1.le,htS⟩) x

/-- Existence and uniqueness of continuous mild solutions for all
sufficiently large cutoffs on any fixed earlier time interval. -/
theorem truncated_mild {S : ℝ} (hS : S < T) :
    ∀ᶠ n in atTop,
      let solves := fun v => Mild v S (profile f T 0)
        (reaction (truncNoise f n T) (truncCounterterm c n T) g v)
      solves (profile f T) ∧ ∀ v, solves v → ∀ t ∈ Ico 0 S, v t = profile f T t := by
  filter_upwards [h.data.eventually_truncations_eq_past hS] with n hn
  have he (v : ℝ → ℝ → ℂ) (t : ℝ) (ht : t ∈ Ioo 0 S) :
      reaction (noise f T) (counterterm c T) g v t =
      reaction (truncNoise f n T) (truncCounterterm c n T) g v t := by
    funext x
    obtain ⟨hξ,_,hC,_⟩ := hn t ht.2.le
    rw [reaction, reaction, hξ, hC]
  exact ⟨h.mild.restrict_source hS.le (he _),fun v hv =>
    h.mild_unique hS.le (hv.restrict_source le_rfl (fun t ht => (he v t ht).symm))⟩

end ClassicalBlowup
end GPAM
