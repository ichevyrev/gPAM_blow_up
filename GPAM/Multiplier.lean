module

public import GPAM.Limits

/-!
# Multiplication by a smooth increment

At small scales, a smooth increment times a unit test is a constant multiple
of another unit test, with a linear gain in the scale. Only the time derivative
and the first two spatial derivatives of the multiplier enter the estimate.
-/

@[expose] public section
noncomputable section

open Set Real

namespace GPAM

variable {φ m : ℝ → ℝ} {Y : ℝ → ℝ → ℝ} {B δ : ℝ}

private theorem abs_mul_quarter {u v : ℝ → ℝ}
    (hu : ∀ x ∈ Icc (-1) 1, |u x| ≤ 1 / 4) (hv : ∀ x, |v x| ≤ 1)
    (hs : tsupport v ⊆ Icc (-1) 1) (x : ℝ) : |u x * v x| ≤ 1 / 4 := by
  by_cases hx : x ∈ Icc (-1 : ℝ) 1
  · rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hv x)).trans (hu x hx)
  rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hs h)), mul_zero, abs_zero]
  norm_num

theorem UnitSlice.mul_quarter (hφ : UnitSlice φ) (hm : ContDiff ℝ 2 m)
    (h₀ : ∀ x ∈ Icc (-1) 1, |m x| ≤ 1 / 4)
    (h₁ : ∀ x ∈ Icc (-1) 1, |deriv m x| ≤ 1 / 4)
    (h₂ : ∀ x ∈ Icc (-1) 1, |deriv (deriv m) x| ≤ 1 / 4) :
    UnitSlice (fun x => m x * φ x) := by
  have dm := hm.differentiable (by norm_num)
  have dφ := hφ.smooth.differentiable (by norm_num)
  have dm' := hm.differentiable_deriv_two
  have dφ' := hφ.smooth.differentiable_deriv_two
  have hs := hφ.support
  have hs' := tsupport_deriv_subset.trans hs
  have hs'' := tsupport_deriv_subset.trans hs'
  have he : deriv (fun x => m x * φ x) =
      fun x => deriv m x * φ x + m x * deriv φ x :=
    funext fun x => deriv_fun_mul (dm x) (dφ x)
  refine ⟨hm.mul hφ.smooth, tsupport_mul_subset_right.trans hs, ?_, ?_, ?_⟩
  · intro x
    exact (abs_mul_quarter h₀ hφ.bound hs x).trans (by norm_num)
  · intro x
    rw [he]
    exact (abs_add_le _ _).trans ((add_le_add (abs_mul_quarter h₁ hφ.bound hs x)
      (abs_mul_quarter h₀ hφ.bound_deriv hs' x)).trans (by norm_num))
  · intro x
    rw [he, deriv_fun_add (f := fun z => deriv m z * φ z) (g := fun z => m z * deriv φ z)      ((dm' x).mul (dφ x)) ((dm x).mul (dφ' x)),
      deriv_fun_mul (dm' x) (dφ x), deriv_fun_mul (dm x) (dφ' x)]
    have hb := abs_mul_quarter h₁ hφ.bound_deriv hs' x
    exact (abs_add_le _ _).trans ((add_le_add
      ((abs_add_le _ _).trans (add_le_add (abs_mul_quarter h₂ hφ.bound hs x) hb))
      ((abs_add_le _ _).trans (add_le_add hb
        (abs_mul_quarter h₀ hφ.bound_deriv_deriv hs'' x)))).trans (by norm_num))

/-- The derivative control needed for the smooth increment in §3. -/
structure DerivativeBound (Y : ℝ → ℝ → ℝ) (B : ℝ) : Prop where
  continuous : Continuous Y.uncurry
  time : ∀ x, Differentiable ℝ (fun t => Y t x)
  space : ∀ t, ContDiff ℝ 2 (Y t)
  dt : ∀ t x, |deriv (fun u => Y u x) t| ≤ B
  dx : ∀ t x, |deriv (Y t) x| ≤ B
  dxx : ∀ t x, |deriv (deriv (Y t)) x| ≤ B

private theorem abs_sub_le_of_deriv {g : ℝ → ℝ} (hd : Differentiable ℝ g)
    (hb : ∀ x, |deriv g x| ≤ B) (x y : ℝ) : |g x - g y| ≤ B * |x - y| :=
  convex_univ.norm_image_sub_le_of_norm_deriv_le
    (fun z _ => hd z) (fun z _ => hb z) (mem_univ y) (mem_univ x)

theorem DerivativeBound.increment (h : DerivativeBound Y B) (t x s y : ℝ) :
    |Y t x - Y s y| ≤ B * |t - s| + B * |x - y| :=
  (abs_sub_le (Y t x) (Y s x) (Y s y)).trans (add_le_add
    (abs_sub_le_of_deriv (h.time x) (fun u => h.dt u x) t s)
    (abs_sub_le_of_deriv ((h.space s).differentiable (by norm_num)) (h.dx s) x y))

/-- Pull back a normalized increment to the coordinates of the unit test. -/
def scaledIncrement (Y : ℝ → ℝ → ℝ) (B δ s y t x : ℝ) : ℝ :=
  (Y (s + δ ^ 2 * t) (y + δ * x) - Y s y) / (8 * B * δ)

theorem deriv_scaledIncrement (Y : ℝ → ℝ → ℝ) (B δ s y t : ℝ) :
    deriv (scaledIncrement Y B δ s y t) =
      fun x => δ * deriv (Y (s + δ ^ 2 * t)) (y + δ * x) / (8 * B * δ) := by
  funext x
  unfold scaledIncrement
  rw [deriv_div_const, deriv_sub_const,
    deriv_comp_mul_left δ (fun z => Y (s + δ ^ 2 * t) (y + z)), deriv_comp_const_add,
    smul_eq_mul]

theorem deriv_deriv_scaledIncrement (Y : ℝ → ℝ → ℝ) (B δ s y t : ℝ) :
    deriv (deriv (scaledIncrement Y B δ s y t)) =
      fun x => δ * (δ * deriv (deriv (Y (s + δ ^ 2 * t))) (y + δ * x)) / (8 * B * δ) := by
  funext x
  rw [deriv_scaledIncrement, deriv_div_const, deriv_const_mul_field,
    deriv_comp_mul_left δ (fun z => deriv (Y (s + δ ^ 2 * t)) (y + z)), deriv_comp_const_add,
    smul_eq_mul]

theorem DerivativeBound.scaled_slice (h : DerivativeBound Y B) (hB : 0 < B) (hδ : 0 < δ)
    (hd : δ ≤ 1) (s y : ℝ) {t : ℝ} (ht : t ∈ Icc (-1) 1) (hφ : UnitSlice φ) :
    UnitSlice (fun x => scaledIncrement Y B δ s y t x * φ x) := by
  have hr : 0 < 8 * B * δ := by positivity
  have hsq : δ ^ 2 ≤ δ := by nlinarith
  have hc : ContDiff ℝ 2 (scaledIncrement Y B δ s y t) := by
    unfold scaledIncrement
    exact (((h.space _).comp (contDiff_const.add
      (contDiff_const.mul contDiff_id))).sub contDiff_const).div_const _
  refine hφ.mul_quarter hc ?_ ?_ ?_
  · intro x hx
    rw [scaledIncrement, abs_div, abs_of_pos hr, div_le_iff₀ hr]
    refine (h.increment _ _ _ _).trans ?_
    rw [add_sub_cancel_left, add_sub_cancel_left, abs_mul, abs_mul, abs_of_pos hδ,
      abs_of_nonneg (sq_nonneg _)]
    have ht' := (mul_le_of_le_one_right (sq_nonneg δ) (abs_le.mpr ht)).trans hsq
    have hx' := mul_le_of_le_one_right hδ.le (abs_le.mpr hx)
    exact (add_le_add (mul_le_mul_of_nonneg_left ht' hB.le)
      (mul_le_mul_of_nonneg_left hx' hB.le)).trans_eq (by ring)
  · intro x _
    rw [deriv_scaledIncrement, abs_div, abs_of_pos hr, div_le_iff₀ hr, abs_mul, abs_of_pos hδ]
    exact (mul_le_mul_of_nonneg_left (h.dx _ _) hδ.le).trans (by nlinarith)
  · intro x _
    rw [deriv_deriv_scaledIncrement, abs_div, abs_of_pos hr, div_le_iff₀ hr, abs_mul,
      abs_mul, abs_of_pos hδ, ← mul_assoc, ← sq]
    refine (mul_le_mul hsq (h.dxx _ _) (abs_nonneg _) hδ.le).trans ?_
    nlinarith

theorem DerivativeBound.scaled_unitTest {ψ : ℝ → ℝ → ℝ} (h : DerivativeBound Y B) (hB : 0 < B)
    (hδ : 0 < δ) (hd : δ ≤ 1) (s y : ℝ) (hψ : UnitTest ψ) :
    UnitTest (fun t x => scaledIncrement Y B δ s y t x * ψ t x) := by
  have hm : Continuous (fun z : ℝ × ℝ => (s + δ ^ 2 * z.1, y + δ * z.2)) := by fun_prop
  refine ⟨(((h.continuous.comp hm).sub continuous_const).div_const _).mul hψ.continuous, ?_, ?_⟩
  · intro t
    by_cases ht : t ∈ Icc (-1 : ℝ) 1
    · exact h.scaled_slice hB hδ hd s y ht (hψ.slice t)
    have hzero := hψ.slice t
    rw [hψ.time_support _ ht] at hzero
    simpa [hψ.time_support _ ht, Pi.zero_def] using hzero
  · intro t ht
    simp [hψ.time_support _ ht, Pi.zero_def]

/-- Testing a product with a smooth increment gains a factor of the scale. -/
theorem TestBound.mul_increment {g ψ : ℝ → ℝ → ℝ} {a C : ℝ} (hg : TestBound g a C)
    (h : DerivativeBound Y B) (hB : 0 < B) (hψ : UnitTest ψ)
    (hδ : 0 < δ) (hd : δ ≤ 1) (s y : ℝ) :
    |testPair (fun t x => (Y t x - Y s y) * g t x) ψ δ s y| ≤
      8 * B * C * δ ^ (1 + a) := by
  let ψ' (t x : ℝ) := scaledIncrement Y B δ s y t x * ψ t x
  have hψ' : UnitTest ψ' := h.scaled_unitTest hB hδ hd s y hψ
  have he (t x : ℝ) : (Y t x - Y s y) * g t x * scaledTest ψ δ s y t x =
      8 * B * δ * (g t x * scaledTest ψ' δ s y t x) := by
    unfold scaledTest testSlice ψ' scaledIncrement
    rw [mul_div_cancel₀ _ (sq_pos_of_pos hδ).ne', mul_div_cancel₀ _ hδ.ne',
      add_sub_cancel, add_sub_cancel]
    field_simp
  have hp : testPair (fun t x => (Y t x - Y s y) * g t x) ψ δ s y =
      8 * B * δ * testPair g ψ' δ s y := by
    unfold testPair
    simp_rw [he, MeasureTheory.integral_const_mul]
  rw [hp, abs_mul, abs_of_pos (by positivity : 0 < 8 * B * δ)]
  refine (mul_le_mul_of_nonneg_left (hg ψ' hψ' δ hδ s y) (by positivity : 0 ≤ 8 * B * δ)).trans_eq ?_
  rw [rpow_add hδ, rpow_one]
  ring

end GPAM
