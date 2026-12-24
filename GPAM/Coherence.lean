module

public import GPAM.Centered
public import GPAM.Holder
public import GPAM.CenterLimits

/-!
# Off-center testing from re-expansion

A test at the second point has scale `δ / L`, while the two base points
are separated by at most `δ` in space and `δ²` in time. Constants may
depend on the fixed scale ratio `L ≥ 1`.
-/

public section
noncomputable section

open MeasureTheory Real Filter

namespace GPAM.Reconstruction

/-- Uniform testing of an increment about the second base point. -/
@[expose] def Coherent (G : ℝ → ℝ → ℝ → ℝ → ℝ) (a L C : ℝ) : Prop :=
  ∀ φ : ℝ → ℝ → ℝ, UnitTest φ → ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ s y u v : ℝ,
    |u - s| ≤ δ^2 → |v - y| ≤ δ →
      |testPair (G s y - G u v) φ (δ/L) u v| ≤ C * δ ^ a

variable {ι : Type*} {I : Finset ι} {b : ι → ℝ} {a L A B C D : ℝ}

/-- The first pair of arguments is the base point of the field. -/
abbrev Germ := ℝ → ℝ → ℝ → ℝ → ℝ

variable {G G' : Germ} {c c' H H' : ι → Germ}

theorem Coherent.mono (h : Coherent G a L C) (hCD : C ≤ D) : Coherent G a L D :=
  fun φ hφ δ hδ hδ' s y u v ht hx =>
    (h φ hφ δ hδ hδ' s y u v ht hx).trans
      (mul_le_mul_of_nonneg_right hCD (rpow_nonneg hδ.le _))

/-- Re-expansion based at `(u,v)`. Coefficients use the order of the
arguments in `Γ (u,v) (s,y)`. -/
@[expose] def expansion (I : Finset ι) (c H : ι → Germ) (s y u v t x : ℝ) : ℝ :=
  ∑ i ∈ I, c i u v s y * H i u v t x

/-- Consistency of a single column of the model on nearby pairs. -/
@[expose] def Reexpands (I : Finset ι) (G : Germ) (c H : ι → Germ) : Prop :=
  ∀ s y u v, parabolicDist u v s y ≤ 2 →
    G s y - G u v = expansion I c H s y u v

/-- Weighted estimates on the strictly lower coefficients of the column. -/
@[expose] def CoefficientBound (I : Finset ι) (b : ι → ℝ) (c : ι → Germ) (a A : ℝ) : Prop :=
  ∀ i ∈ I, ∀ u v s y, parabolicDist u v s y ≤ 2 →
    |c i u v s y| ≤ A * parabolicDist u v s y ^ (a - b i)

/-- Loss from the parabolic rectangle and the smaller test scale. -/
@[expose] def scaleFactor (I : Finset ι) (b : ι → ℝ) (a L : ℝ) : ℝ :=
  ∑ i ∈ I, (2 : ℝ) ^ (a - b i) / L ^ b i

theorem scaleFactor_nonneg (I : Finset ι) (b : ι → ℝ) (a : ℝ) (hL : 1 ≤ L) :
    0 ≤ scaleFactor I b a L := by
  have : 0 < L := zero_lt_one.trans_le hL
  exact Finset.sum_nonneg fun i _ ↦ by positivity

/-- Pairing commutes with finite sums indexed by arbitrary symbols. -/
theorem pair_sum {f : ι → ℝ → ℝ → ℝ} {φ : ℝ → ℝ → ℝ} {η : ℝ}
    (hf : ∀ i ∈ I, Continuous (f i).uncurry)
    (hφ : UnitTest φ) (hη : 0 < η) (u v : ℝ) :
    testPair (fun t x ↦ ∑ i ∈ I, f i t x) φ η u v =
      ∑ i ∈ I, testPair (f i) φ η u v := by
  unfold testPair
  simp_rw [Finset.sum_mul]
  have hi (t : ℝ) := integral_finsetSum I (fun i hi ↦ hφ.integrable_space (hf i hi) hη u v t)
  simp_rw [hi]
  exact integral_finsetSum I (fun i hi ↦ hφ.integrable_time (hf i hi) hη u v)

/-- Continuity in the variables tested against the re-expansion. -/
theorem expansion_continuous (c : ι → Germ) (s y u v : ℝ)
    (hH : ∀ i ∈ I, CenteredBound (H i) (b i) B) :
    Continuous (expansion I c H s y u v).uncurry :=
  continuous_finsetSum I fun i hi ↦ continuous_const.mul ((hH i hi).continuous u v)

private theorem rectangle {s y u v δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (ht : |u - s| ≤ δ ^ 2) (hx : |v - y| ≤ δ) :
    parabolicDist u v s y ≤ 2 * δ ∧ parabolicDist u v s y ≤ 2 := by
  have he : parabolicDist u v s y ≤ 2 * δ := by
    rw [two_mul]
    exact add_le_add (sqrt_le_iff.mpr ⟨hδ.le, ht⟩) hx
  exact ⟨he, he.trans (by linarith)⟩

private theorem term_le {z r e d δ : ℝ} (he : e ≤ a)
    (hA : 0 ≤ A) (hL : 1 ≤ L) (hd : 0 ≤ d) (hd' : d ≤ 2 * δ) (hδ : 0 < δ)
    (hz : |z| ≤ A * d ^ (a - e)) (hr : |r| ≤ B * (δ / L) ^ e) :
    |z * r| ≤ A * B * ((2 : ℝ) ^ (a - e) / L ^ e) * δ ^ a := by
  have hL' := zero_lt_one.trans_le hL
  have hz' := hz.trans (mul_le_mul_of_nonneg_left
    (rpow_le_rpow hd hd' (sub_nonneg.mpr he)) hA)
  rw [abs_mul]
  apply (mul_le_mul hz' hr (abs_nonneg _) ((abs_nonneg _).trans hz')).trans_eq
  rw [mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hδ.le, div_rpow hδ.le hL'.le]
  have : δ ^ (a - e) * δ ^ e = δ ^ a := by rw [← rpow_add hδ, sub_add_cancel]
  rw [← this]
  ring

private theorem expansion_bound (hb : ∀ i ∈ I, b i < a) (hL : 1 ≤ L)
    (hA : 0 ≤ A) (hc : CoefficientBound I b c a A)
    (hH : ∀ i ∈ I, CenteredBound (H i) (b i) B)
    {φ : ℝ → ℝ → ℝ} (hφ : UnitTest φ) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1)
    {s y u v : ℝ} (ht : |u - s| ≤ δ ^ 2) (hx : |v - y| ≤ δ) :
    |testPair (expansion I c H s y u v) φ (δ / L) u v| ≤
      A * B * scaleFactor I b a L * δ ^ a := by
  obtain ⟨hd, hd'⟩ := rectangle hδ hδ' ht hx
  have hL' := zero_lt_one.trans_le hL
  have hp := div_pos hδ hL'
  have hp' := (div_le_one hL').mpr (hδ'.trans hL)
  let f (i : ι) (t x : ℝ) := c i u v s y * H i u v t x
  have hf : ∀ i ∈ I, Continuous (f i).uncurry :=
    fun i hi ↦ continuous_const.mul ((hH i hi).continuous u v)
  unfold expansion scaleFactor
  rw [pair_sum hf hφ hp, Finset.mul_sum, Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hf' : testPair (f i) φ (δ / L) u v =
      c i u v s y * testPair (H i u v) φ (δ / L) u v := by
    unfold testPair f
    simp_rw [mul_assoc, integral_const_mul]
  rw [hf']
  exact term_le (hb i hi).le hA hL (parabolicDist_nonneg _ _ _ _) hd hδ
    (hc i hi u v s y hd') ((hH i hi).bound φ hφ _ hp hp' u v)

/-- Off-center bound obtained from the coefficients and the centered tests
of each lower symbol. Distinct indices can have the same degree. -/
theorem Reexpands.coherent (h : Reexpands I G c H) (hb : ∀ i ∈ I, b i < a)
    (hL : 1 ≤ L) (hA : 0 ≤ A) (hc : CoefficientBound I b c a A)
    (hH : ∀ i ∈ I, CenteredBound (H i) (b i) B) :
    Coherent G a L (A * B * scaleFactor I b a L) := by
  intro φ hφ δ hδ hδ' s y u v ht hx
  rw [h s y u v (rectangle hδ hδ' ht hx).2]
  exact expansion_bound hb hL hA hc hH hφ hδ hδ' ht hx

/-- Decompose the difference of two expansions, one factor at a time. -/
theorem expansion_sub (I : Finset ι) (c c' H H' : ι → Germ) (s y u v : ℝ) :
    expansion I c H s y u v - expansion I c' H' s y u v =
      expansion I (c - c') H s y u v - expansion I c' (H' - H) s y u v := by
  funext t x
  simp only [Pi.sub_apply, expansion, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- In the difference, either a coefficient or a lower field is replaced
by its increment. Only the original bound of the other factor is needed. -/
theorem Reexpands.coherent_sub (h : Reexpands I G c H) (h' : Reexpands I G' c' H')
    (hb : ∀ i ∈ I, b i < a) (hL : 1 ≤ L) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hc' : CoefficientBound I b c' a A) (hc : CoefficientBound I b (c - c') a C)
    (hH : ∀ i ∈ I, CenteredBound (H i) (b i) B)
    (hH' : ∀ i ∈ I, CenteredBound (H i - H' i) (b i) D) :
    Coherent (G - G') a L ((C * B + A * D) * scaleFactor I b a L) := by
  intro φ hφ δ hδ hδ' s y u v ht hx
  have hd := (rectangle hδ hδ' ht hx).2
  have hsub : ∀ i ∈ I, CenteredBound ((H' - H) i) (b i) D := by
    intro i hi
    simpa only [Pi.sub_apply, neg_sub] using (hH' i hi).neg
  change |testPair (G s y - G' s y - (G u v - G' u v)) φ (δ / L) u v| ≤ _
  rw [sub_sub_sub_comm, h s y u v hd, h' s y u v hd, expansion_sub,
    testPair_sub (expansion_continuous _ s y u v hH)
      (expansion_continuous _ s y u v hsub) hφ (div_pos hδ (zero_lt_one.trans_le hL)),
    add_mul, add_mul]
  exact (abs_sub _ _).trans (add_le_add
    (expansion_bound hb hL hC hc hH hφ hδ hδ' ht hx)
    (expansion_bound hb hL hA hc' hsub hφ hδ hδ' ht hx))

/-- For each fixed scale ratio, Cauchy estimates on the re-expansion
coefficients and lower fields imply the off-center Cauchy estimate.
The tail index can depend on the ratio, but is uniform over the centers,
scales, and tests. -/
theorem coherent_cauchy {G : ℕ → Germ} {c H : ℕ → ι → Germ}
    (h : ∀ n, Reexpands I (G n) (c n) (H n)) (hb : ∀ i ∈ I, b i < a)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hc : ∀ n, CoefficientBound I b (c n) a A)
    (hH : ∀ n, ∀ i ∈ I, CenteredBound (H n i) (b i) B)
    (hcc : ∀ ε : ℝ, 0 < ε → ∃ J : ℕ, ∀ m ≥ J, ∀ n ≥ J,
      CoefficientBound I b (c n - c m) a ε)
    (hHC : ∀ i ∈ I, CenteredCauchy (fun n ↦ H n i) (b i))
    (hL : 1 ≤ L) {ε : ℝ} (hε : 0 < ε) :
    ∃ J : ℕ, ∀ m ≥ J, ∀ n ≥ J, Coherent (G n - G m) a L ε := by
  let K := (B + A) * scaleFactor I b a L
  have hK : 0 ≤ K := mul_nonneg (add_nonneg hB hA) (scaleFactor_nonneg I b a hL)
  let η := ε / (K + 1)
  have hη : 0 < η := div_pos hε (by positivity)
  have htail : ∀ᶠ J : ℕ in atTop, ∀ i ∈ I, ∀ m ≥ J, ∀ n ≥ J,
      CenteredBound (H n i - H m i) (b i) η := by
    apply (Finset.eventually_all I).mpr
    intro i hi
    obtain ⟨J, hJ⟩ := hHC i hi η hη
    filter_upwards [eventually_ge_atTop J] with M hM m hm n hn
    exact hJ m (hM.trans hm) n (hM.trans hn)
  obtain ⟨J,hJ⟩ := htail.exists
  obtain ⟨J',hJ'⟩ := hcc η hη
  refine ⟨max J J', fun m hm n hn ↦ ?_⟩
  obtain ⟨hm₁,hm₂⟩ := max_le_iff.mp hm
  obtain ⟨hn₁,hn₂⟩ := max_le_iff.mp hn
  apply ((h n).coherent_sub (h m) hb hL hA hη.le (hc m) (hJ' m hm₂ n hn₂) (hH n)
    (fun i hi ↦ hJ i hi m hm₁ n hn₁)).mono
  calc
    _ = η * K := by unfold K; ring
    _ ≤ η * (K + 1) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hη.le
    _ = ε := div_mul_cancel₀ _ (by positivity)

end GPAM.Reconstruction
