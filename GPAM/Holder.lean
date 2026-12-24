module

public import GPAM.Multiplier

/-!
# Parabolic Hölder estimates

For exponents strictly between zero and one we use the increment formulation
on the spatial cover. The same constant controls the supremum and seminorm.
-/

@[expose] public section
noncomputable section

open Real Set

namespace GPAM

def parabolicDist (t x s y : ℝ) : ℝ := √|t - s| + |x - y|

theorem parabolicDist_nonneg (t x s y : ℝ) : 0 ≤ parabolicDist t x s y := by
  unfold parabolicDist
  positivity

structure ParabolicHolder (g : ℝ → ℝ → ℝ) (a C : ℝ) : Prop where
  bound : ∀ t x, |g t x| ≤ C
  holder : ∀ t x s y, |g t x - g s y| ≤ C * parabolicDist t x s y ^ a

variable {g k : ℝ → ℝ → ℝ} {a B C : ℝ}

namespace ParabolicHolder

theorem mono (h : ParabolicHolder g a B) (hBC : B ≤ C) : ParabolicHolder g a C :=
  ⟨fun t x => (h.bound t x).trans hBC,
    fun t x s y => (h.holder t x s y).trans
      (mul_le_mul_of_nonneg_right hBC (rpow_nonneg (parabolicDist_nonneg _ _ _ _) a))⟩

theorem neg (h : ParabolicHolder g a C) : ParabolicHolder (-g) a C := by
  constructor
  · intro t x
    simpa using h.bound t x
  · intro t x s y
    simpa only [Pi.neg_apply, neg_sub_neg, abs_sub_comm (g s y)] using h.holder t x s y

theorem add (hg : ParabolicHolder g a B) (hk : ParabolicHolder k a C) :
    ParabolicHolder (g + k) a (B + C) := by
  constructor
  · intro t x
    exact (abs_add_le _ _).trans (add_le_add (hg.bound t x) (hk.bound t x))
  · intro t x s y
    simp only [Pi.add_apply, add_sub_add_comm, add_mul]
    exact (abs_add_le _ _).trans (add_le_add (hg.holder t x s y) (hk.holder t x s y))

theorem sum {u : ℕ → ℝ → ℝ → ℝ} {M : ℕ → ℝ} {S : Finset ℕ}
    (hu : ∀ j ∈ S, ParabolicHolder (u j) a (M j)) :
    ParabolicHolder (fun t x => ∑ j ∈ S, u j t x) a (∑ j ∈ S, M j) := by
  constructor
  · intro t x
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun j hj => (hu j hj).bound t x)
  · intro t x s y
    rw [← Finset.sum_sub_distrib, Finset.sum_mul]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun j hj => (hu j hj).holder t x s y)

/-- For small distances, the linear time modulus is more than sufficient.
At large distances only the sup bound is used. -/
theorem of_space_time (ha : 0 ≤ a) (ha' : a ≤ 1) (hC : 0 ≤ C)
    (hb : ∀ t x, |g t x| ≤ C)
    (hs : ∀ t x y, |x - y| ≤ 1 → |g t x - g t y| ≤ C * |x - y| ^ a)
    (ht : ∀ t s y, |g t y - g s y| ≤ C * |t - s|) :
    ParabolicHolder g a (2 * C) := by
  refine ⟨fun t x => (hb t x).trans (by linarith), ?_⟩
  intro t x s y
  let d := parabolicDist t x s y
  have hd : 0 ≤ d := parabolicDist_nonneg _ _ _ _
  rcases le_total d 1 with h | h
  · have hx : |x - y| ≤ d := le_add_of_nonneg_left (sqrt_nonneg _)
    have hτ : √|t - s| ≤ d := le_add_of_nonneg_right (abs_nonneg _)
    have htime : |t - s| ≤ d ^ a := by
      have hh := sqrt_nonneg |t - s|
      have hl : |t - s| ≤ d := by nlinarith [sq_sqrt (abs_nonneg (t - s))]
      exact hl.trans (by simpa only [rpow_one] using
        rpow_le_rpow_of_exponent_ge' hd h ha ha')
    have hx' := (hs t x y (hx.trans h)).trans
      (mul_le_mul_of_nonneg_left (rpow_le_rpow (abs_nonneg _) hx ha) hC)
    have ht' := (ht t s y).trans (mul_le_mul_of_nonneg_left htime hC)
    rw [mul_assoc, two_mul]
    exact (abs_sub_le _ _ _).trans (add_le_add hx' ht')
  · exact ((abs_sub _ _).trans (add_le_add (hb t x) (hb s y))).trans
      ((two_mul C).symm.le.trans (le_mul_of_one_le_right (by positivity)
        (one_le_rpow h ha)))

end ParabolicHolder

theorem abs_sub_le_of_bounded_deriv {f : ℝ → ℝ} (hd : Differentiable ℝ f)
    (hb : ∀ x, |deriv f x| ≤ B) (x y : ℝ) : |f x - f y| ≤ B * |x - y| :=
  convex_univ.norm_image_sub_le_of_norm_deriv_le
    (fun z _ => hd z) (fun z _ => hb z) (mem_univ y) (mem_univ x)

/-- A bounded remainder needs only its first two partial derivatives, one
in each variable, to transfer the Hölder estimate to the convolution. -/
theorem ParabolicHolder.of_deriv (ha : 0 ≤ a) (ha' : a ≤ 1) (hC : 0 ≤ C)
    (hb : ∀ t x, |g t x| ≤ C) (ht : ∀ x, Differentiable ℝ (fun t => g t x))
    (hx : ∀ t, Differentiable ℝ (g t))
    (hdt : ∀ t x, |deriv (fun u => g u x) t| ≤ C)
    (hdx : ∀ t x, |deriv (g t) x| ≤ C) : ParabolicHolder g a (2 * C) := by
  apply ParabolicHolder.of_space_time ha ha' hC hb
  · intro t x y hxy
    refine (abs_sub_le_of_bounded_deriv (hx t) (hdx t) x y).trans
      (mul_le_mul_of_nonneg_left ?_ hC)
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_ge' (abs_nonneg _) hxy ha ha'
  · exact fun t s y => abs_sub_le_of_bounded_deriv (ht y) (fun u => hdt u y) t s

theorem DerivativeBound.holder (h : DerivativeBound g C) (ha : 0 ≤ a)
    (ha' : a ≤ 1) (hC : 0 ≤ C) (hb : ∀ t x, |g t x| ≤ C) :
    ParabolicHolder g a (2 * C) :=
  ParabolicHolder.of_deriv ha ha' hC hb h.time
    (fun t => (h.space t).differentiable (by norm_num)) h.dt h.dx

end GPAM
