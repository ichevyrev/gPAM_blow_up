module

public import GPAM.TimeRegularNorm
public import GPAM.HolderHeat
public import GPAM.KernelLimit

/-!
# Time derivatives of the full heat potential

Differentiate the spatial primitive W and the Fourier heat correction.
In the latter, the time derivatives fall on the compactly supported
source coefficients. At each order the series of spatial Hölder norms
is summable on the full time axis.
-/

@[expose] public section
noncomputable section

open Real Set Filter Topology
open scoped ContDiff

namespace GPAM.TimeRegular

variable {F f c : ℝ → ℝ} {β α : ℝ}

/-- The values and scaled spatial increments that determine the
Hölder norm. On the diagonal the quotient is defined to be zero. -/
def observed (α : ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ) : ℝ ⊕ ℝ × ℝ → ℝ
  | .inl x => u t x
  | .inr (x,y) => (u t x - u t y) / |x-y| ^ α

theorem observed_bound {u : ℝ → ℝ → ℝ} {M : ℝ} (h : ParabolicHolder u α M)
    (t : ℝ) (i : ℝ ⊕ ℝ × ℝ) : |observed α u t i| ≤ M := by
  rcases i with x | ⟨x,y⟩
  · exact h.bound t x
  have hp := (abs_nonneg _).trans (h.bound t x)
  rw [observed, abs_div, abs_of_nonneg (rpow_nonneg (abs_nonneg _) _)]
  refine div_le_of_le_mul₀ (by positivity) hp ?_
  simpa only [parabolicDist, sub_self, abs_zero, sqrt_zero, zero_add] using h.holder t x t y

theorem observed_deriv {u v : ℝ → ℝ → ℝ}
    (hu : ∀ t x, HasDerivAt (fun s => u s x) (v t x) t) (t : ℝ)
    (i : ℝ ⊕ ℝ × ℝ) : HasDerivAt (fun s => observed α u s i) (observed α v t i) t := by
  rcases i with x | ⟨x,y⟩
  · exact hu t x
  exact ((hu t x).sub (hu t y)).div_const _

theorem smooth_holder_series (u : ℕ → ℕ → ℝ → ℝ → ℝ) (v : ℝ → ℝ → ℝ)
    (hd : ∀ k j, 2 ≤ j → ∀ t x, HasDerivAt (fun s => u k j s x) (u (k+1) j t x) t)
    (hb : ∀ k, ∃ M : ℕ → ℝ, Summable M ∧ ∀ j, 2 ≤ j → ParabolicHolder (u k j) α (M j))
    (hv : ∀ t x, Tendsto (fun n => ∑ j ∈ Finset.Icc 2 n, u 0 j t x) atTop (𝓝 (v t x))) :
    Smooth (observed α v) := by
  refine smooth_series (fun k j => observed α (u k j)) _
    (fun k j hj => observed_deriv (hd k j hj)) ?_ ?_
  · intro k
    obtain ⟨M,hM,hm⟩ := hb k
    exact ⟨M,hM,fun j hj => observed_bound (hm j hj)⟩
  rintro t (x | ⟨x,y⟩)
  · exact hv t x
  simp only [observed, ← Finset.sum_div, Finset.sum_sub_distrib]
  exact ((hv t x).sub (hv t y)).div_const _

open Heat

/-- Every time derivative of the primitive amplitude satisfies the same
two-derivative heat control, with its own summable majorant. -/
theorem amp_control (k : ℕ) :
    ∃ M : ℕ → ℝ, Summable M ∧ ∀ j, 2 ≤ j → ∀ T,
      Control (iteratedDeriv k (amplitudeW j T)) (M j) := by
  have ht (q : ℕ) :
      ∃ M : ℕ → ℝ, Summable M ∧ ∀ j, 2 ≤ j → ∀ T t,
        |iteratedDeriv q (amplitudeW j T) t| ≤ M j := by
    obtain ⟨M,hM,hm⟩ := modeCoeff_deriv_summable zero_lt_one q
    refine ⟨M,hM, fun j hj T t => ?_⟩
    unfold amplitudeW
    rw [iteratedDeriv_div_const]
    exact hm j hj T t
  obtain ⟨A,hA,ha⟩ := ht k
  obtain ⟨B,hB,hb⟩ := ht (k+1)
  obtain ⟨C,hC,hc⟩ := ht (k+2)
  refine ⟨_, (hA.abs.add hB.abs).add hC.abs, fun j hj T => ?_⟩
  have hs (q : ℕ) : ContDiff ℝ ∞ (iteratedDeriv q (amplitudeW j T)) ∧
      HasCompactSupport (iteratedDeriv q (amplitudeW j T)) := by
    induction q with
    | zero =>
      rw [iteratedDeriv_zero]
      refine ⟨(contDiff_modeCoeff zero_lt_one hj T).div_const _, ?_⟩
      unfold amplitudeW
      simp_rw [div_eq_mul_inv]
      exact (hasCompactSupport_modeCoeff zero_lt_one hj T).mul_right
    | succ q ih =>
      rw [iteratedDeriv_succ]
      exact ⟨(contDiff_infty_iff_deriv.mp ih.1).2, ih.2.deriv⟩
  refine ⟨(hs k).1, (hs k).2, fun t => (ha j hj T t).trans ?_, ?_, ?_⟩
  · linarith [le_abs_self (A j), abs_nonneg (B j), abs_nonneg (C j)]
  · intro t
    rw [← iteratedDeriv_succ]
    exact (hb j hj T t).trans (by linarith [abs_nonneg (A j), le_abs_self (B j), abs_nonneg (C j)])
  intro t
  rw [← iteratedDeriv_succ, ← iteratedDeriv_succ]
  exact (hc j hj T t).trans (by linarith [abs_nonneg (A j), abs_nonneg (B j), le_abs_self (C j)])

def primitive (F : ℝ → ℝ) (T : ℝ) (k j : ℕ) (t x : ℝ) :=
  iteratedDeriv k (amplitudeW j T) t * per F (2^j*x)

def correction (F : ℝ → ℝ) (T : ℝ) (k j : ℕ) :=
  part F (iteratedDeriv k (amplitudeW j T)) j 0

theorem primitive_dt (F : ℝ → ℝ) (T : ℝ) (k j : ℕ) (hj : 2 ≤ j) (t x : ℝ) :
    HasDerivAt (fun s => primitive F T k j s x) (primitive F T (k+1) j t x) t := by
  obtain ⟨_,_,ha⟩ := amp_control k
  unfold primitive
  rw [iteratedDeriv_succ]
  exact (((ha j hj T).smooth.differentiable (by simp) t).hasDerivAt.mul_const _)

theorem correction_dt (h : RealBump F f c) (T : ℝ) (k j : ℕ) (hj : 2 ≤ j) (t x : ℝ) :
    HasDerivAt (fun s => correction F T k j s x) (correction F T (k+1) j t x) t := by
  obtain ⟨_,_,ha⟩ := amp_control k
  unfold correction
  rw [iteratedDeriv_succ]
  exact part_time h (ha j hj T) j t x

theorem correction_bound (h : RealBump F f c) (hb : 1 < β) (hb' : β < 4/3) (k : ℕ) :
    ∃ M : ℕ → ℝ, Summable M ∧ ∀ j, 2 ≤ j → ∀ T,
      ParabolicHolder (correction F T k j) (2-β) (M j) := by
  obtain ⟨M,hM,hm⟩ := amp_control k
  let A := ∑' m, ‖coeff (base F) m‖
  refine ⟨_, (hM.mul_right A).mul_left 2, fun j hj T => ?_⟩
  have ha := hm j hj T
  have hu := abs_part h ha.zero ha.first j (by decide : 0 ≤ 2)
  exact (part_bound h ha j).holder (by linarith) (by linarith)
    ((abs_nonneg _).trans (hu 0 0)) hu

private theorem profile_holder (h : RealBump F f c) (hb : 1 < β) (hb' : β < 4/3) :
    ∃ B : ℝ, 0 < B ∧ ∀ x y, |per F x - per F y| ≤ B * |x-y| ^ (2-β) := by
  have hs := per_smooth h.support_F h.smooth_F
  obtain ⟨hd, hd'⟩ := contDiff_infty_iff_deriv.mp hs
  have hp : Function.Periodic (deriv (per F)) (2 * π) := by
    rw [deriv_per h.support_F]
    exact per_periodic _
  obtain ⟨A, hA, ha⟩ := periodic_abs_bound two_pi_pos.ne' (per_periodic F) hs.continuous
  obtain ⟨B, _, hB⟩ := periodic_abs_bound two_pi_pos.ne' hp hd'.continuous
  have hh : ParabolicHolder (fun _ x => per F x) (2-β) (2 * max A B) :=
    ParabolicHolder.of_deriv (by linarith) (by linarith) (by positivity)
      (fun _ x => (ha x).trans (le_max_left ..)) (fun _ => differentiable_const _)
      (fun _ => hd) (fun _ _ => by simpa using hA.le.trans (le_max_left A B))
      (fun _ x => (hB x).trans (le_max_right ..))
  refine ⟨2 * max A B, by positivity, fun x y => ?_⟩
  simpa only [parabolicDist, sub_self, abs_zero, sqrt_zero, zero_add] using hh.holder 0 x 0 y

theorem primitive_space (h : RealBump F f c) (hb : 1 < β) (hb' : β < 4/3) (k : ℕ) :
    ∃ M : ℕ → ℝ, Summable M ∧ (∀ j, 0 ≤ M j) ∧ ∀ j, 2 ≤ j → ∀ T t x y,
      |primitive F T k j t x - primitive F T k j t y| ≤ M j * |x-y| ^ (2-β) := by
  obtain ⟨D,hD,hd⟩ := modeCoeff_deriv_bound zero_lt_one k
  obtain ⟨C,hC,hc⟩ := profile_holder h hb hb'
  have hs := summable_dyadic_log_pow_mul_rpow (2*k+2) (by linarith : 1-β < 0)
  refine ⟨_, hs.mul_left (D*C), fun j => ?_, fun j hj T t x y => ?_⟩
  · have := log_nonneg (one_le_pow₀ (one_le_two : (1:ℝ) ≤ 2) (n := j))
    positivity
  let n := (2 : ℝ) ^ j
  have hn : 0 < n := by positivity
  have hL : 0 < 1 + log n := add_pos_of_pos_of_nonneg zero_lt_one (log_nonneg (one_le_pow₀ one_le_two))
  unfold primitive amplitudeW
  rw [← mul_sub, abs_mul, iteratedDeriv_div_const, abs_div, abs_of_nonneg (sq_nonneg ((2 : ℝ)^j))]
  calc
    _ ≤ D*n*(1+log n)^(2*k+2)/n^2 * (C * |n*x-n*y|^(2-β)) :=
      mul_le_mul (div_le_div_of_nonneg_right (hd j hj T t) (sq_nonneg _))
        (hc _ _) (abs_nonneg _) (by positivity)
    _ = _ := by
      have he : n ^ (2-β) = n * n ^ (1-β) := by
        rw [show (2 : ℝ)-β = 1 + (1-β) by ring, rpow_add hn, rpow_one]
      rw [← mul_sub, abs_mul, abs_of_pos hn, mul_rpow hn.le (abs_nonneg _), he]
      change _ = D*C*((1+log n)^(2*k+2)*n^(1-β)) * |x-y|^(2-β)
      field_simp

theorem primitive_bound (h : RealBump F f c) (hb : 1 < β) (hb' : β < 4/3) (k : ℕ) :
    ∃ M : ℕ → ℝ, Summable M ∧ ∀ j, 2 ≤ j → ∀ T,
      ParabolicHolder (primitive F T k j) (2-β) (M j) := by
  obtain ⟨A,hA,hA₀,ha⟩ := h.potentialTerm_time_majorant k
  obtain ⟨B,hB,hB₀,hb₀⟩ := primitive_space h hb hb' k
  obtain ⟨C,hC,hC₀,hc⟩ := h.potentialTerm_time_majorant (k+1)
  have he (j q : ℕ) (T t y : ℝ) :
      iteratedDeriv q (fun s => potentialTerm F T j s y) t = primitive F T q j t y := by
    unfold potentialTerm primitive amplitudeW
    rw [iteratedDeriv_mul_const_field]
  refine ⟨_, ((hA.add hB).add hC).mul_left 2, fun j hj T => ?_⟩
  apply ParabolicHolder.of_space_time (by linarith) (by linarith)
    (add_nonneg (add_nonneg (hA₀ j) (hB₀ j)) (hC₀ j))
  · intro t x
    rw [← he]
    exact (ha j hj T t x).trans (by linarith [hB₀ j, hC₀ j])
  · intro t x y _
    exact (hb₀ j hj T t x y).trans
      (mul_le_mul_of_nonneg_right (by linarith [hA₀ j, hC₀ j]) (by positivity))
  · intro t s y
    refine abs_sub_le_of_bounded_deriv (fun u => (primitive_dt F T k j hj u y).differentiableAt)
      (fun u => ?_) t s
    rw [(primitive_dt F T k j hj u y).deriv, ← he]
    exact (hc j hj T u y).trans (by linarith [hA₀ j, hB₀ j])

theorem primitive_smooth (h : RealBump F f c) (T : ℝ) (hb : 1 < β) (hb' : β < 4/3) :
    Smooth (observed (2-β) (spatialPotential F T)) := by
  refine smooth_holder_series (primitive F T) _ (primitive_dt F T) ?_ ?_
  · intro k
    obtain ⟨M,hM,hm⟩ := primitive_bound h hb hb' k
    exact ⟨M,hM,fun j hj => hm j hj T⟩
  intro t x
  simp only [primitive, iteratedDeriv_zero]
  exact h.tendsto_truncPotential T t x

/-- Remark 3.3 for the full heat potential. -/
theorem heat_smooth (h : RealBump F f c) (T : ℝ) (hb : 1 < β) (hb' : β < 4/3) :
    Smooth (observed (2-β) (holderLimit (fun n => heatPotential F n T))) := by
  refine smooth_holder_series (fun k j => primitive F T k j + correction F T k j) _ ?_ ?_ ?_
  · intro k j hj t x
    exact (primitive_dt F T k j hj t x).add (correction_dt h T k j hj t x)
  · intro k
    obtain ⟨A,hA,ha⟩ := primitive_bound h hb hb' k
    obtain ⟨B,hB,hb⟩ := correction_bound h hb hb' k
    exact ⟨_,hA.add hB, fun j hj => (ha j hj T).add (hb j hj T)⟩
  intro t x
  simp only [Pi.add_apply, Finset.sum_add_distrib, primitive, correction, iteratedDeriv_zero]
  exact h.tendsto_heatPotential T t x

end GPAM.TimeRegular
