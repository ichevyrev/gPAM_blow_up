module

public import GPAM.TimeRegularNorm
public import GPAM.SpatialConvergence

/-!
# Remark 3.3 for ξ and E

A time derivative costs at most two logarithms even after squaring
the amplitude, by the Leibniz formula. The spatial testing estimates
are therefore summable at every fixed derivative order.
-/

@[expose] public section
noncomputable section

open Real Set Filter Topology MeasureTheory
open scoped ContDiff

namespace GPAM.TimeRegular

abbrev Test := {φ : ℝ → ℝ // UnitSlice φ} × Ioc (0 : ℝ) 1 × ℝ

/-- The normalized pairings whose supremum is the spatial test norm. -/
def tested (σ : ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ) (i : Test) : ℝ :=
  spatialPair (u t) i.1.val i.2.1.val i.2.2 / i.2.1.val ^ σ

variable {F f c : ℝ → ℝ} {β : ℝ}

/-- The coefficient of E at frequency n. -/
def squareCoeff (j : ℕ) (T t : ℝ) :=
  modeCoeff 1 j T t ^ 2 / ((2 : ℝ) ^ j) ^ 2

theorem squareCoeff_deriv_bound (q : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ j : ℕ, 2 ≤ j → ∀ T t,
    |iteratedDeriv q (squareCoeff j T) t| ≤ B * (1 + log ((2 : ℝ) ^ j)) ^ (2*q+4) := by
  choose A hA ha using fun i => modeCoeff_deriv_bound (k := 1) zero_lt_one i
  let D (i : ℕ) := (q.choose i : ℝ) * A i * A (q-i)
  have hD (i : ℕ) : 0 ≤ D i := by
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hA i).le) (hA _).le
  refine ⟨1 + ∑ i ∈ Finset.range (q+1), D i,
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun i _ => hD i), ?_⟩
  intro j hj T t
  let n := (2 : ℝ) ^ j
  let L := 1 + log n
  let a := modeCoeff 1 j T
  have hn : 0 < n := by positivity
  have hL : 0 < L := add_pos_of_pos_of_nonneg zero_lt_one (log_nonneg (one_le_pow₀ one_le_two))
  have hs : ContDiffAt ℝ q a t := ((contDiff_modeCoeff zero_lt_one hj T).of_le (by simp)).contDiffAt
  have heq : squareCoeff j T = fun s => (a * a) s / n^2 := by
    funext s
    simp only [squareCoeff, sq, Pi.mul_apply, a, n]
  rw [heq]
  change |iteratedDeriv q (fun s => (a * a) s / n^2) t| ≤ _ * L ^ (2*q+4)
  rw [iteratedDeriv_div_const, iteratedDeriv_mul hs hs, abs_div, abs_of_pos (sq_pos_of_pos hn),
    div_le_iff₀ (sq_pos_of_pos hn)]
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left zero_le_one) (by positivity)) (by positivity))
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (ha i j hj T t) (Nat.cast_nonneg _))
    (ha (q-i) j hj T t) (abs_nonneg _) ?_).trans_eq ?_
  · change 0 ≤ _ * (_ * n * L ^ (2*i+2))
    have := hA i
    positivity
  · have he : 2*q+4 = (2*i+2) + (2*(q-i)+2) := by
      have := Finset.mem_range.mp hi
      omega
    rw [he, pow_add]
    unfold D L n
    ring

private theorem smooth_tested_series
    (g : ℝ → ℝ) (hg : Continuous g) (a : ℕ → ℝ → ℝ)
    (ha : ∀ j, 2 ≤ j → ContDiff ℝ ∞ (a j)) (v : ℝ → ℝ → ℝ) (σ : ℝ)
    (hv : ∀ t, ∀ᶠ n : ℕ in atTop, v t = fun x => ∑ j ∈ Finset.Icc 2 n, a j t * g (2^j*x))
    (hb : ∀ q : ℕ, ∃ M : ℕ → ℝ, Summable M ∧ ∀ j : ℕ, 2 ≤ j → ∀ t : ℝ,
      ∀ δ : ℝ, 0 < δ → ∀ y : ℝ, ∀ φ : ℝ → ℝ, UnitSlice φ →
      |iteratedDeriv q (a j) t| * |∫ x, g (2^j*x) * testSlice δ y φ x| ≤
        M j * (δ ^ 2)⁻¹ * δ ^ σ) :
    Smooth (tested σ v) := by
  let B (j : ℕ) (i : Test) :=
    spatialPair (fun x => g (2^j*x)) i.1.val i.2.1.val i.2.2 / i.2.1.val ^ σ
  refine smooth_series (fun q j t i => iteratedDeriv q (a j) t * B j i) _ ?_ ?_ ?_
  · intro q j hj t i
    rw [iteratedDeriv_succ]
    exact (((contDiff_iff_iteratedDeriv.mp (ha j hj)).2 q (ENat.natCast_lt_top _) t).hasDerivAt.mul_const _)
  · intro q
    obtain ⟨M, hM, hm⟩ := hb q
    refine ⟨M, hM, fun j hj t ⟨⟨φ,hφ⟩,⟨δ,hδ, _⟩,y⟩ => ?_⟩
    change |iteratedDeriv q (a j) t * (spatialPair _ φ δ y / δ ^ σ)| ≤ M j
    rw [spatialPair_eq hδ, abs_mul, abs_div, abs_of_pos (rpow_pos_of_pos hδ σ), abs_mul,
      abs_of_pos (sq_pos_of_pos hδ), ← mul_div_assoc, mul_left_comm]
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hm j hj t δ hδ y φ hφ)
      (sq_nonneg δ)) (by positivity)).trans_eq ?_
    have := rpow_pos_of_pos hδ σ
    field_simp
  rintro t ⟨⟨φ,hφ⟩,⟨δ,hδ,_⟩,y⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hv t] with n hn
  simp only [tested, B, hn, iteratedDeriv_zero, spatialPair_eq hδ]
  simp_rw [Finset.sum_mul]
  rw [integral_finsetSum]
  · simp only [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show (fun x => a j t * g (2 ^ j * x) * testSlice δ y φ x) =
        fun x => a j t * (g (2 ^ j * x) * testSlice δ y φ x) from funext fun _ => mul_assoc ..,
      integral_const_mul]
    ring
  intro j _
  apply Continuous.integrable_of_hasCompactSupport
  · have := (hφ.smooth_testSlice δ y).continuous
    fun_prop
  · exact (hφ.compact_testSlice hδ y).mul_left

private theorem weighted_pairing (h : RealBump F f c) (hb : 1 < β) (hb' : β < 4/3)
    (q : ℕ) :
    ∃ M : ℕ → ℝ, Summable (fun j => (1 + log ((2:ℝ)^j))^(2*q) * M j) ∧
      ∀ j, PairingBound F f c β (M j) j := by
  obtain ⟨B, _, hB⟩ := h.pairing_bound_of_scale_bounds
  let L (j : ℕ) := 1 + log ((2 : ℝ) ^ j)
  let a (j : ℕ) := L j ^ 2 * ((2 : ℝ) ^ j) ^ (1-β)
  let b (j : ℕ) := L j ^ 4 * ((2 : ℝ) ^ j) ^ (2-2*β)
  refine ⟨fun j => B * (a j + b j), ?_, fun j => hB β _ j ?_⟩
  · have hs := ((summable_dyadic_log_pow_mul_rpow (2*q+2) (by linarith : 1-β < 0)).add
      (summable_dyadic_log_pow_mul_rpow (2*q+4) (by linarith : 2-2*β < 0))).mul_left B
    refine hs.congr fun j => ?_
    simp only [a, b, L]
    rw [pow_add _ (2*q) 2, pow_add _ (2*q) 4]
    ring
  intro δ hδ
  have hn : 0 < (2 : ℝ) ^ j := by positivity
  have ha : 0 ≤ a j := by unfold a; positivity
  have hb₀ : 0 ≤ b j := by unfold b; positivity
  exact ⟨(first_scale_bound hn hδ hb hb').trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hb₀) (by positivity)),
    (second_scale_bound hn hδ hb hb').trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left ha) (by positivity))⟩

/-- The extension of ξ by zero through and beyond T is smooth in the
spatial test norm with exponent −β. -/
theorem noise_smooth (h : RealBump F f c) (T : ℝ) (hb : 1 < β) (hb' : β < 4/3) :
    Smooth (tested (-β) (noise f T)) := by
  refine smooth_tested_series (per f) (per_smooth h.support_f h.smooth_f).continuous
    (fun j => modeCoeff 1 j T) (fun _ hj => contDiff_modeCoeff zero_lt_one hj T) _ _ ?_ ?_
  · exact fun t => (h.stable_slice T t).mono fun _ hn => hn.1.symm
  intro q
  obtain ⟨B,hB,hbq⟩ := modeCoeff_deriv_bound (k := 1) zero_lt_one q
  obtain ⟨M,hM,hm⟩ := weighted_pairing h hb hb' q
  refine ⟨_, hM.mul_left B, fun j hj t δ hδ y φ hφ => ?_⟩
  let L := 1 + log ((2:ℝ)^j)
  have hc : 0 ≤ B * L^(2*q) := mul_nonneg hB.le (by rw [mul_comm 2, pow_mul]; positivity)
  have he := mul_le_mul_of_nonneg_left (hm j δ hδ y φ hφ).1 hc
  refine (mul_le_mul_of_nonneg_right (hbq j hj T t) (abs_nonneg _)).trans ?_
  rw [pow_add]
  unfold L at he
  exact (le_of_eq (by ring)).trans (he.trans_eq (by ring))

/-- The mean-zero product E has the same smooth time dependence at
spatial exponent α−β. -/
theorem product_smooth (h : RealBump F f c) (T : ℝ) (hb : 1 < β) (hb' : β < 4/3) :
    Smooth (tested (2-2*β) (spatialPotential F T * noise f T - counterterm c T)) := by
  refine smooth_tested_series _ h.smooth_per_Ff_sub_c.continuous
    (fun j => squareCoeff j T)
    (fun _ hj => ((contDiff_modeCoeff zero_lt_one hj T).pow 2).div_const _) _ _ ?_ ?_
  · exact fun t => (h.stable_slice T t).mono fun _ hn => hn.2.2.symm
  intro q
  obtain ⟨B,hB,hbq⟩ := squareCoeff_deriv_bound q
  obtain ⟨M,hM,hm⟩ := weighted_pairing h hb hb' q
  refine ⟨_, hM.mul_left B, fun j hj t δ hδ y φ hφ => ?_⟩
  let L := 1 + log ((2:ℝ)^j)
  have hc : 0 ≤ B * L^(2*q) := mul_nonneg hB.le (by rw [mul_comm 2, pow_mul]; positivity)
  have he := mul_le_mul_of_nonneg_left (hm j δ hδ y φ hφ).2 hc
  refine (mul_le_mul_of_nonneg_right (hbq j hj T t) (abs_nonneg _)).trans ?_
  rw [pow_add]
  unfold L at he
  exact (le_of_eq (by ring)).trans (he.trans_eq (by ring))

end GPAM.TimeRegular
