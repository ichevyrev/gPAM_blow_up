module

public import GPAM.Coherence

/-!
# Off-center testing on compact rectangles

At a fixed positive scale the values of the re-expansion coefficients on a
rectangle control all pairings with tests centered anywhere in that rectangle.
The first base point is fixed and need not lie in the rectangle.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Filter

namespace GPAM.Reconstruction

/-- Uniform testing at the second point in a fixed parabolic rectangle. -/
def BoxBound (G : Germ) (s y R δ C : ℝ) : Prop :=
  ∀ u v : ℝ, |u| ≤ R ^ 2 → |v| ≤ R → ∀ φ : ℝ → ℝ → ℝ, UnitTest φ →
    |testPair (G s y - G u v) φ δ u v| ≤ C

/-- Absolute coefficient bounds with a fixed first base point and the second
point in the indicated rectangle. -/
def BoxCoefficientBound {ι : Type*} (I : Finset ι) (c : ι → Germ) (s y R A : ℝ) : Prop :=
  ∀ i ∈ I, ∀ u v : ℝ, |u| ≤ R ^ 2 → |v| ≤ R → |c i u v s y| ≤ A

variable {ι : Type*} {I : Finset ι} {b : ι → ℝ} {s y R A B δ : ℝ}

theorem BoxCoefficientBound.pair_le {c H : ι → Germ} (hc : BoxCoefficientBound I c s y R A)
    (hH : ∀ i ∈ I, CenteredBound (H i) (b i) B)
    (hδ : 0 < δ) (hd : δ ≤ 1) {u v : ℝ} (hu : |u| ≤ R ^ 2) (hv : |v| ≤ R)
    {φ : ℝ → ℝ → ℝ} (hφ : UnitTest φ) :
    |testPair (expansion I c H s y u v) φ δ u v| ≤ A * B * ∑ i ∈ I, δ ^ b i := by
  let F (i : ι) (t x : ℝ) := c i u v s y * H i u v t x
  have hf : ∀ i ∈ I, Continuous (F i).uncurry :=
    fun i hi ↦ continuous_const.mul ((hH i hi).continuous u v)
  unfold expansion
  rw [pair_sum hf hφ hδ, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i hi ↦ ?_)
  have he : testPair (F i) φ δ u v = c i u v s y * testPair (H i u v) φ δ u v := by
    unfold testPair F
    simp_rw [mul_assoc, integral_const_mul]
  have hz := hc i hi u v hu hv
  rw [he, abs_mul, mul_assoc]
  exact mul_le_mul hz ((hH i hi).bound φ hφ δ hδ hd u v) (abs_nonneg _)
    ((abs_nonneg _).trans hz)

theorem box_expansion_sub {G G' : Germ} {c c' H H' : ι → Germ} {C D : ℝ}
    (h : ∀ u v, G s y - G u v = expansion I c H s y u v)
    (h' : ∀ u v, G' s y - G' u v = expansion I c' H' s y u v)
    (hc' : BoxCoefficientBound I c' s y R A)
    (hc : BoxCoefficientBound I (c - c') s y R C)
    (hH : ∀ i ∈ I, CenteredBound (H i) (b i) B)
    (hH' : ∀ i ∈ I, CenteredBound (H' i - H i) (b i) D)
    (hδ : 0 < δ) (hd : δ ≤ 1) :
    BoxBound (G - G') s y R δ ((C * B + A * D) * ∑ i ∈ I, δ ^ b i) := by
  intro u v hu hv φ hφ
  have hsub : ∀ i ∈ I, CenteredBound ((H' - H) i) (b i) D := hH'
  change |testPair (G s y - G' s y - (G u v - G' u v)) φ δ u v| ≤ _
  rw [sub_sub_sub_comm, h u v, h' u v, expansion_sub,
    testPair_sub (expansion_continuous _ s y u v hH)
      (expansion_continuous _ s y u v hsub) hφ hδ, add_mul]
  exact (abs_sub ..).trans (add_le_add (hc.pair_le hH hδ hd hu hv hφ)
    (hc'.pair_le hsub hδ hd hu hv hφ))

/-- Consistency at arbitrary pairs and uniform convergence on compact sets
of the coefficients give both uniform boundedness and the Cauchy estimate
at every fixed positive scale and fixed first base point. -/
theorem box_expansion {G : ℕ → Germ} {c H : ℕ → ι → Germ}
    (h : ∀ n s y u v, G n s y - G n u v = expansion I (c n) (H n) s y u v)
    (hB : 0 ≤ B)
    (hH : ∀ n, ∀ i ∈ I, CenteredBound (H n i) (b i) B)
    (hHC : ∀ i ∈ I, CenteredCauchy (fun n ↦ H n i) (b i))
    (hc : ∀ s y R, 1 ≤ R → ∃ A : ℝ, 0 ≤ A ∧ ∀ n, BoxCoefficientBound I (c n) s y R A)
    (hcc : ∀ s y R, 1 ≤ R → ∀ ε : ℝ, 0 < ε → ∃ J : ℕ, ∀ m ≥ J, ∀ n ≥ J,
      BoxCoefficientBound I (c n - c m) s y R ε) :
    ∀ s y R, 1 ≤ R → ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      (∃ C : ℝ, 0 ≤ C ∧ ∀ n, BoxBound (G n) s y R δ C) ∧
      (∀ ε : ℝ, 0 < ε → ∃ J : ℕ, ∀ m ≥ J, ∀ n ≥ J, BoxBound (G n - G m) s y R δ ε) := by
  intro s y R hR δ hδ hd
  obtain ⟨A, hA, ha⟩ := hc s y R hR
  let S := ∑ i ∈ I, δ ^ b i
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ by positivity
  constructor
  · refine ⟨A * B * S, by positivity, fun n u v hu hv φ hφ ↦ ?_⟩
    rw [h n s y u v]
    exact (ha n).pair_le (hH n) hδ hd hu hv hφ
  intro ε hε
  let K := (B + A) * S
  have hK : 0 ≤ K := mul_nonneg (add_nonneg hB hA) hS
  let η := ε / (K + 1)
  have hη : 0 < η := div_pos hε (by positivity)
  have ht : ∀ᶠ J : ℕ in atTop, ∀ i ∈ I, ∀ m ≥ J, ∀ n ≥ J,
      CenteredBound (H n i - H m i) (b i) η := by
    apply (Finset.eventually_all I).mpr
    intro i hi
    obtain ⟨J, hj⟩ := hHC i hi η hη
    filter_upwards [eventually_ge_atTop J] with M hM m hm n hn
    exact hj m (hM.trans hm) n (hM.trans hn)
  obtain ⟨J, hj⟩ := ht.exists
  obtain ⟨L, hl⟩ := hcc s y R hR η hη
  refine ⟨max J L, fun m hm n hn u v hu hv φ hφ ↦ ?_⟩
  obtain ⟨hmJ, hmL⟩ := max_le_iff.mp hm
  obtain ⟨hnJ, hnL⟩ := max_le_iff.mp hn
  apply (box_expansion_sub (h n s y) (h m s y) (ha m) (hl m hmL n hnL) (hH n)
    (fun i hi ↦ hj i hi n hnJ m hmJ) hδ hd u v hu hv φ hφ).trans
  calc
    _ = η * K := by unfold K S; ring
    _ ≤ η * (K + 1) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hη.le
    _ = ε := div_mul_cancel₀ _ (by positivity)

end GPAM.Reconstruction
