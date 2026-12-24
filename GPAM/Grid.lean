module

public import GPAM.Multiplier

/-!
# Smooth partitions on a finite grid

The difference of two shifted smooth transitions has support in `[-1,1]`.
Its translates telescope to one on the whole grid interval, including both
endpoints. One normalization gives a unit slice independently of the mesh.
-/

public section

open Real Set
open scoped ContDiff

namespace GPAM.Reconstruction

/-- Node `i` of the uniform grid of mesh `1 / L`, starting at `-1`. -/
@[expose] noncomputable def node (L i : ℕ) : ℝ := (i : ℝ) / L - 1

theorem node_mem {L i : ℕ} (hL : 1 ≤ L) (hi : i ∈ Finset.range (2 * L + 1)) :
    node L i ∈ Icc (-1) 1 := by
  have hp : 0 < (L : ℝ) := by exact_mod_cast hL
  have hb : (i : ℝ) ≤ 2 * L := by
    exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have he := (div_le_iff₀ hp).mpr hb
  unfold node
  exact ⟨by linarith [div_nonneg (Nat.cast_nonneg i) hp.le], by linarith⟩

private noncomputable def tile (x : ℝ) : ℝ := smoothTransition (x + 1) - smoothTransition x

private theorem tile_smooth : ContDiff ℝ ∞ tile := by
  unfold tile
  fun_prop

private theorem tile_support : tsupport tile ⊆ Icc (-1) 1 := by
  refine closure_minimal ?_ isClosed_Icc
  intro x hx
  change tile x ≠ 0 at hx
  constructor
  · by_contra! h
    exact hx (by rw [tile, smoothTransition.zero_of_nonpos (by linarith),
      smoothTransition.zero_of_nonpos (by linarith), sub_zero])
  · by_contra! h
    exact hx (by rw [tile, smoothTransition.one_of_one_le (by linarith),
      smoothTransition.one_of_one_le h.le, sub_self])

private theorem tile_sum {L : ℕ} (hL : 1 ≤ L) {u : ℝ} (hu : u ∈ Icc (-1) 1) :
    (∑ i ∈ Finset.range (2 * L + 1), tile ((L : ℝ) * (u - node L i))) = 1 := by
  have hp : 0 < (L : ℝ) := by exact_mod_cast hL
  let v (i : ℕ) := smoothTransition ((L : ℝ) * (u + 1) + 1 - i)
  have he (i : ℕ) : tile ((L : ℝ) * (u - node L i)) = v i - v (i + 1) := by
    have hi : (L : ℝ) * (u - node L i) = L * (u + 1) - i := by
      rw [node, mul_sub, mul_sub, mul_div_cancel₀ _ hp.ne']
      ring
    rw [hi, tile]
    unfold v
    rw [Nat.cast_succ, sub_add_eq_add_sub, add_sub_add_right_eq_sub]
  rw [Finset.sum_congr rfl (fun i _ => he i), Finset.sum_range_sub']
  unfold v
  push_cast
  rw [smoothTransition.one_of_one_le (by nlinarith [hu.1]),
    smoothTransition.zero_of_nonpos (by nlinarith [hu.2]), sub_zero]

private theorem normalize_tile : ∃ A : ℝ, 0 < A ∧ UnitSlice (fun x => A * tile x) := by
  have hs : HasCompactSupport tile :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport tile) tile_support
  have hd := (contDiff_infty_iff_deriv.mp tile_smooth).2
  obtain ⟨C₀,h₀⟩ := hs.exists_bound_of_continuous tile_smooth.continuous
  obtain ⟨C₁,h₁⟩ := hs.deriv.exists_bound_of_continuous hd.continuous
  obtain ⟨C₂,h₂⟩ := hs.deriv.deriv.exists_bound_of_continuous (hd.continuous_deriv (by simp))
  let C := max 1 (max C₀ (max C₁ C₂))
  have hC : 0 < C := zero_lt_one.trans_le (le_max_left ..)
  have hb {x : ℝ} (hx : ‖x‖ ≤ C) : |C⁻¹ * x| ≤ 1 := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hC), inv_mul_le_iff₀ hC, mul_one]
    exact hx
  refine ⟨C⁻¹, inv_pos.mpr hC, contDiff_const.mul (tile_smooth.of_le (by simp)),
    tsupport_mul_subset_right.trans tile_support, ?_, ?_, ?_⟩
  · exact fun x => hb ((h₀ x).trans ((le_max_left ..).trans (le_max_right ..)))
  · rw [deriv_const_mul_field']
    exact fun x => hb ((h₁ x).trans
      ((le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..))))
  · rw [deriv_const_mul_field', deriv_const_mul_field']
    exact fun x => hb ((h₂ x).trans
      ((le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..))))

/-- The same smooth function works on every finite grid. -/
theorem exists_smooth_tile : ∃ (A : ℝ) (ψ : ℝ → ℝ), 0 < A ∧ ContDiff ℝ ∞ ψ ∧ UnitSlice ψ ∧
    ∀ L : ℕ, 1 ≤ L → ∀ u ∈ Icc (-1 : ℝ) 1,
      (∑ i ∈ Finset.range (2 * L + 1), ψ ((L : ℝ) * (u - node L i))) = A := by
  obtain ⟨A,hA,hψ⟩ := normalize_tile
  refine ⟨A, fun x => A * tile x, hA, contDiff_const.mul tile_smooth, hψ, fun L hL u hu => ?_⟩
  rw [← Finset.mul_sum, tile_sum hL hu, mul_one]

theorem exists_tile : ∃ (A : ℝ) (ψ : ℝ → ℝ), 0 < A ∧ UnitSlice ψ ∧
    ∀ L : ℕ, 1 ≤ L → ∀ u ∈ Icc (-1 : ℝ) 1,
      (∑ i ∈ Finset.range (2 * L + 1), ψ ((L : ℝ) * (u - node L i))) = A := by
  obtain ⟨A,ψ,hA,_,hψ,he⟩ := exists_smooth_tile
  exact ⟨A,ψ,hA,hψ,he⟩

end GPAM.Reconstruction
