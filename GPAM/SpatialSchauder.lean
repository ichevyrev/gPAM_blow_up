module

public import GPAM.TimeRegularHeat
public import GPAM.SpatialKernel
public import GPAM.EntireConvergence

/-!
# The smoother difference in Proposition 3.2

The spatial primitive and its time derivative converge in parabolic
Hölder regularity α. For the heat correction the time derivative has
the same estimate. Its equation identifies the second space derivative.
These estimates survive the addition of the whole smooth convolution.
-/

@[expose] public section
noncomputable section

open Real Filter Topology
open scoped ContDiff

namespace GPAM.Six
open Negative

variable {F f c : ℝ → ℝ} {β α : ℝ} {K : Field}

theorem Remainder.mixed_kernel (hK : Remainder K) (q : List Axis) : Remainder (mixed q K) := by
  refine ⟨(mixed_control hK.smooth q).1, ?_, ?_⟩
  · intro t
    obtain ⟨L,hL,_,he⟩ := hK.cut (t+1)
    rw [← mixed_agree (fun s hs => he s hs.le) q _ (lt_add_one t)]
    exact (band_mixed hL q).periodic t
  intro t ht
  have he' : ∀ s < 0, K s = (0 : Field) s := fun s hs => hK.causal s hs
  rw [mixed_agree he' q t ht]
  have hz : mixed q (0 : Field) = 0 := by
    induction q with
    | nil => rfl
    | cons a q ih =>
      cases a <;> funext t x <;> simp [mixed, ih, kernelDt, kernelDx]
  rw [hz]
  rfl

theorem BoundedPartials.mixed_kernel (hk : BoundedPartials K) (q : List Axis) :
    BoundedPartials (mixed q K) := by
  intro p
  rw [← mixed_append]
  exact hk _

theorem mixed_sub_smooth {u v : Field}
    (hu : ContDiff ℝ ∞ u.uncurry) (hv : ContDiff ℝ ∞ v.uncurry) (q : List Axis) :
    mixed q (u-v) = mixed q u - mixed q v := by
  induction q with
  | nil => rfl
  | cons a q ih =>
    have h := (mixed_control hu q).1.differentiable (by simp)
    have h' := (mixed_control hv q).1.differentiable (by simp)
    cases a with
    | time =>
      rw [mixed,ih,mixed,mixed]
      funext t x
      have hd : Differentiable ℝ (fun s => mixed q u s x) :=
        h.comp (differentiable_id.prodMk (differentiable_const x))
      have hd' : Differentiable ℝ (fun s => mixed q v s x) :=
        h'.comp (differentiable_id.prodMk (differentiable_const x))
      exact ((hd t).hasDerivAt.sub (hd' t).hasDerivAt).deriv
    | space =>
      rw [mixed,ih,mixed,mixed]
      funext t x
      have hd : Differentiable ℝ (mixed q u t) :=
        h.comp ((differentiable_const t).prodMk differentiable_id)
      have hd' : Differentiable ℝ (mixed q v t) :=
        h'.comp ((differentiable_const t).prodMk differentiable_id)
      exact ((hd x).hasDerivAt.sub (hd' x).hasDerivAt).deriv

theorem Remainder.heat (hK : Remainder K) : Remainder (scalarHeat K) := by
  have ht := hK.mixed_kernel [.time]
  have hx := hK.dx.dx
  change Remainder (mixed [.time] K - kernelDx (kernelDx K))
  refine ⟨ht.smooth.sub hx.smooth, fun t => (ht.periodic t).sub (hx.periodic t), ?_⟩
  intro t h
  simp only [Pi.sub_apply,ht.causal t h,hx.causal t h,sub_self]

theorem BoundedPartials.heat (hk : BoundedPartials K) (hK : Remainder K) :
    BoundedPartials (scalarHeat K) := by
  intro q
  obtain ⟨A,hA,ha⟩ := hk.mixed_kernel [.time] q
  obtain ⟨B,hB,hb⟩ := hk.dx.dx q
  refine ⟨A+B, by positivity, fun t x => ?_⟩
  change |mixed q (mixed [.time] K - kernelDx (kernelDx K)) t x| ≤ _
  rw [mixed_sub_smooth (hK.mixed_kernel [.time]).smooth hK.dx.dx.smooth]
  exact (abs_sub _ _).trans (add_le_add (ha t x) (hb t x))

/-- Uniform convergence in the parabolic Hölder norm on the whole cover. -/
structure HolderConvergence (g : ℕ → Field) (u : Field) (α : ℝ) : Prop where
  bounded : ∃ C : ℝ, 0 < C ∧ ∀ n, ParabolicHolder (g n) α C
  close : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ParabolicHolder (g n - u) α ε

namespace HolderConvergence

variable {g h : ℕ → Field} {u v : Field}

theorem pointwise (hg : HolderConvergence g u α) (t x : ℝ) :
    Tendsto (fun n => g n t x) atTop (𝓝 (u t x)) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [hg.close _ (half_pos he)] with n hn
  rw [Real.dist_eq]
  exact (hn.bound t x).trans_lt (half_lt_self he)

theorem limit_bound (hg : HolderConvergence g u α) : ∃ C : ℝ, 0 < C ∧ ParabolicHolder u α C := by
  obtain ⟨C,hC,h⟩ := hg.bounded
  exact ⟨C,hC,ParabolicHolder.of_tendsto hg.pointwise (.of_forall h)⟩

theorem neg (hg : HolderConvergence g u α) : HolderConvergence (fun n => -g n) (-u) α := by
  obtain ⟨C,hC,h⟩ := hg.bounded
  refine ⟨⟨C,hC,fun n => (h n).neg⟩, fun ε he => ?_⟩
  filter_upwards [hg.close ε he] with n hn
  simpa only [neg_sub_neg, neg_sub] using hn.neg

theorem add (hg : HolderConvergence g u α) (hh : HolderConvergence h v α) :
    HolderConvergence (fun n => g n + h n) (u+v) α := by
  obtain ⟨A,hA,ha⟩ := hg.bounded
  obtain ⟨B,hB,hb⟩ := hh.bounded
  refine ⟨⟨A+B, by positivity, fun n => (ha n).add (hb n)⟩, fun ε he => ?_⟩
  filter_upwards [hg.close _ (half_pos he), hh.close _ (half_pos he)] with n hn hm
  rw [add_sub_add_comm]
  exact (hn.add hm).mono (add_halves ε).le

theorem dt (hg : HolderConvergence g u α)
    (hs : ∀ n, ContDiff ℝ ∞ (g n).uncurry)
    (hd : HolderConvergence (fun n => kernelDt (g n)) v α) :
    (∀ t x, HasDerivAt (fun s => u s x) (kernelDt u t x) t) ∧
    HolderConvergence (fun n => kernelDt (g n)) (kernelDt u) α := by
  have hlim (t x : ℝ) : HasDerivAt (fun s => u s x) (v t x) t := by
    refine hasDerivAt_of_tendstoUniformly (f := fun n s => g n s x)
      (g' := fun s => v s x) (f' := fun n s => kernelDt (g n) s x)
      (Metric.tendstoUniformly_iff.mpr ?_) (.of_forall ?_) (fun s => hg.pointwise s x) t
    · intro ε he
      filter_upwards [hd.close _ (half_pos he)] with n hn s
      rw [dist_comm, Real.dist_eq]
      exact (hn.bound s x).trans_lt (half_lt_self he)
    intro n s
    have hh : Differentiable ℝ (fun r => g n r x) :=
      ((hs n).differentiable (by simp)).comp (differentiable_id.prodMk (differentiable_const x))
    exact (hh s).hasDerivAt
  have he : kernelDt u = v := funext fun t => funext fun x => (hlim t x).deriv
  rw [he]
  exact ⟨hlim,hd⟩

theorem dx (hg : HolderConvergence g u α)
    (hs : ∀ n, ContDiff ℝ ∞ (g n).uncurry)
    (hd : HolderConvergence (fun n => kernelDx (g n)) v α) :
    (∀ t x, HasDerivAt (u t) (kernelDx u t x) x) ∧
    HolderConvergence (fun n => kernelDx (g n)) (kernelDx u) α := by
  have hlim (t x : ℝ) : HasDerivAt (u t) (v t x) x := by
    refine hasDerivAt_of_tendstoUniformly (f := fun n => g n t)
      (g' := v t) (f' := fun n => kernelDx (g n) t)
      (Metric.tendstoUniformly_iff.mpr ?_) (.of_forall ?_) (hg.pointwise t) x
    · intro ε he
      filter_upwards [hd.close _ (half_pos he)] with n hn s
      rw [dist_comm, Real.dist_eq]
      exact (hn.bound t s).trans_lt (half_lt_self he)
    intro n s
    have hh : Differentiable ℝ (g n t) :=
      ((hs n).differentiable (by simp)).comp ((differentiable_const t).prodMk differentiable_id)
    exact (hh s).hasDerivAt
  have he : kernelDx u = v := funext fun t => funext fun x => (hlim t x).deriv
  rw [he]
  exact ⟨hlim,hd⟩

end HolderConvergence

private theorem sum_convergence {u : ℕ → Field} {M : ℕ → ℝ} (hM : Summable M)
    (hu : ∀ j, 2 ≤ j → ParabolicHolder (u j) α (M j)) :
    ∃ U : Field, HolderConvergence (fun n t x => ∑ j ∈ Finset.Icc 2 n, u j t x) U α := by
  let g (n : ℕ) (t x : ℝ) := ∑ j ∈ Finset.Icc 2 n, u j t x
  have hc (ε : ℝ) (he : 0 < ε) :
      ∃ J : ℕ, ∀ m ≥ J, ∀ n ≥ J, ParabolicHolder (g n - g m) α ε := by
    obtain ⟨S,hS⟩ := summable_iff_vanishing_norm.mp hM ε he
    have hh {m n : ℕ} (hm : S.sup id ≤ m) (hmn : m ≤ n) :
        ParabolicHolder (g n - g m) α ε := by
      let R := Finset.Icc 2 n \ Finset.Icc 2 m
      have hj : ∀ j ∈ R, 2 ≤ j := fun _ h => (Finset.mem_Icc.mp (Finset.mem_sdiff.mp h).1).1
      have hd : Disjoint R S := by
        refine Finset.disjoint_left.mpr fun j hr hs => (Finset.mem_sdiff.mp hr).2 ?_
        exact Finset.mem_Icc.mpr ⟨hj j hr, (Finset.le_sup (f := id) hs).trans hm⟩
      have heq : g n - g m = fun t x => ∑ j ∈ R, u j t x := by
        funext t x
        exact (Finset.sum_sdiff_eq_sub (Finset.Icc_subset_Icc le_rfl hmn)).symm
      rw [heq]
      exact (ParabolicHolder.sum (M := M) (fun j h => hu j (hj j h))).mono
        ((le_abs_self _).trans (hS R hd).le)
    refine ⟨S.sup id, fun m hm n hn => ?_⟩
    rcases le_total m n with h|h
    · exact hh hm h
    simpa only [neg_sub] using (hh hn h).neg
  refine ⟨holderLimit g, ?_, fun ε he => ?_⟩
  · refine ⟨1 + ∑' j, |M j|, by positivity, fun n => ?_⟩
    refine (ParabolicHolder.sum (M := M) (fun j hj => hu j (Finset.mem_Icc.mp hj).1)).mono ?_
    exact (Finset.sum_le_sum (fun j _ => le_abs_self (M j))).trans
      ((hM.abs.sum_le_tsum _ (fun j _ => abs_nonneg _)).trans (le_add_of_nonneg_left zero_le_one))
  obtain ⟨J,hJ⟩ := hc ε he
  filter_upwards [eventually_ge_atTop J] with n hn
  exact holderLimit_error (g := g) (n := n) (tendsto_holderLimit hc)
    ((eventually_ge_atTop J).mono fun m hm => hJ m hm n hn)

/-- All derivatives of the smooth convolution converge with a parabolic
Hölder estimate. The integration uses the fixed global remainder. -/
theorem Remainder.conv_convergence (hK : Remainder K) (hk : BoundedPartials K)
    (h : RealBump F f c) (T : ℝ) (hb : 1 < β) (hb' : β < 4/3) (q : List Axis) :
    HolderConvergence (fun n => mixed q (kernelConv K (truncPotential F n T) T))
      (mixed q (kernelConv K (spatialPotential F T) T)) (2-β) := by
  obtain ⟨C,hC,hc⟩ := (hK.mixed_kernel q).conv_bounds (hk.mixed_kernel q)
  have hu := h.continuous_spatialPotential T
  obtain ⟨A,hA,ha⟩ := h.holder_truncPotential hb hb'
  refine ⟨⟨2*(C*A), by positivity, fun n => ?_⟩, fun ε he => ?_⟩
  · have hv := (h.smooth_truncPotential n T).continuous
    rw [hK.conv_mixed hv]
    obtain ⟨hd,hm⟩ := hc hA hv (ha T n).bound T
    exact hd.holder (by linarith) (by linarith) (by positivity) hm
  have hε := div_pos (half_pos he) hC
  filter_upwards [h.spatialPotential_error hε] with n hn
  have hv := (h.smooth_truncPotential n T).continuous
  have hd : Continuous (truncPotential F n T - spatialPotential F T).uncurry := hv.sub hu
  obtain ⟨hd',hm⟩ := hc hε hd (hn T) T
  rw [hK.conv_mixed hv, hK.conv_mixed hu,
    ← kernelConv_sub (hK.mixed_kernel q).smooth.continuous hv hu]
  exact (hd'.holder (a := 2-β) (by linarith) (by linarith) (by positivity) hm).mono
    (by rw [mul_div_cancel₀ _ hC.ne',mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)])

open Heat TimeRegular

private theorem gradient_dt {a : ℝ → ℝ} {M : ℝ} (h : RealBump F f c)
    (hc : Control a M) (j : ℕ) (t x : ℝ) :
    HasDerivAt (fun s => part F a j 1 s x) (part F (deriv a) j 1 t x) t :=
  hasDerivAt_tsum (g := fun m s => term F a j 1 m s x)
    (g' := fun m s => term F (deriv a) j 1 m s x) (majorant h M)
    (fun m s => (adjustment_deriv hc.smooth hc.compact _ s).mul_const _)
    (fun m s => term_bound F hc.first hc.second (by decide : 1 ≤ 2) j m s x)
    (parts_sum h hc j (by decide : 1 ≤ 2) t x).summable t

private theorem gradient_bound (h : RealBump F f c) (hb : 1 < β) (hb' : β < 4/3)
    (T : ℝ) (k : ℕ) :
    ∃ M : ℕ → ℝ, Summable M ∧ ∀ j, 2 ≤ j →
      ParabolicHolder (part F (iteratedDeriv k (amplitudeW j T)) j 1) (2-β) (M j) := by
  obtain ⟨A,hA,ha⟩ := amp_control k
  let D := ∑' m, ‖coeff (base F) m‖
  refine ⟨_,(hA.mul_right D).mul_left 2,fun j hj => ?_⟩
  have hc := ha j hj T
  have hx := abs_part h hc.zero hc.first j (by decide : 1 ≤ 2)
  have ht := gradient_dt h hc j
  have hs := part_space h hc j (by decide : 1+1 ≤ 2)
  refine ParabolicHolder.of_deriv (by linarith) (by linarith)
    ((abs_nonneg _).trans (hx 0 0)) hx
    (fun x t => (ht t x).differentiableAt) (fun t x => (hs t x).differentiableAt) ?_ ?_
  · intro t x
    rw [(ht t x).deriv]
    exact abs_part h hc.first hc.second j (by decide) t x
  intro t x
  rw [(hs t x).deriv]
  exact abs_part h hc.zero hc.first j (by decide) t x

theorem primitive_convergence (h : RealBump F f c) (T : ℝ)
    (hb : 1 < β) (hb' : β < 4/3) :
    HolderConvergence (fun n => truncPotential F n T) (spatialPotential F T) (2-β) := by
  obtain ⟨A,hA,ha⟩ := h.holder_truncPotential hb hb'
  refine ⟨⟨A,hA,ha T⟩, fun ε he => ?_⟩
  obtain ⟨J,hJ⟩ := h.holder_truncPotential_limit hb hb' he
  rw [← h.holderLimit_spatialPotential]
  exact eventually_atTop.2 ⟨J,hJ T⟩

theorem primitive_dt_convergence (h : RealBump F f c) (T : ℝ)
    (hb : 1 < β) (hb' : β < 4/3) :
    (∀ t x, HasDerivAt (fun s => spatialPotential F T s x)
      (kernelDt (spatialPotential F T) t x) t) ∧
    HolderConvergence (fun n => kernelDt (truncPotential F n T))
      (kernelDt (spatialPotential F T)) (2-β) := by
  have hc := primitive_convergence h T hb hb'
  obtain ⟨M,hM,hm⟩ := primitive_bound h hb hb' 1
  obtain ⟨U,hU⟩ := sum_convergence hM (fun j hj => hm j hj T)
  have he (n : ℕ) : kernelDt (truncPotential F n T) =
      fun t x => ∑ j ∈ Finset.Icc 2 n, primitive F T 1 j t x := by
    funext t x
    have hh := HasDerivAt.fun_sum (u := Finset.Icc 2 n)
      (fun j hj => primitive_dt F T 0 j (Finset.mem_Icc.mp hj).1 t x)
    simp only [primitive,iteratedDeriv_zero] at hh
    exact hh.deriv
  exact hc.dt (fun n => h.smooth_truncPotential n T) (v := U) (by simp_rw [he]; exact hU)

private theorem heat_smooth_remainder (h : RealBump F f c) (T : ℝ) (n : ℕ) :
    ContDiff ℝ ∞ (Heat.remainder F n T).uncurry := by
  have he : Heat.remainder F n T = heatPotential F n T - truncPotential F n T := by
    rw [heatPotential, add_sub_cancel_left]
  rw [he]
  exact (h.smooth_heatPotential n T).sub (h.smooth_truncPotential n T)

private theorem full_correction (h : RealBump F f c) (T : ℝ)
    (hb : 1 < β) (hb' : β < 4/3) (q : List Axis)
    (hq : q = [] ∨ q = [.time] ∨ q = [.space] ∨ q = [.time,.space] ∨ q = [.space,.space]) :
    ∃ U : Field, HolderConvergence (fun n => mixed q (Heat.remainder F n T)) U (2-β) := by
  have ht : ∃ U : Field, HolderConvergence (fun n => kernelDt (Heat.remainder F n T)) U (2-β) := by
    obtain ⟨M,hM,hm⟩ := correction_bound h hb hb' 1
    have he (n : ℕ) : kernelDt (Heat.remainder F n T) =
        fun t x => ∑ j ∈ Finset.Icc 2 n, TimeRegular.correction F T 1 j t x := by
      funext t x
      have hh := HasDerivAt.fun_sum (u := Finset.Icc 2 n)
        (fun j hj => correction_dt h T 0 j (Finset.mem_Icc.mp hj).1 t x)
      simp only [TimeRegular.correction,iteratedDeriv_zero] at hh
      exact hh.deriv
    simp_rw [he]
    exact sum_convergence hM (fun j hj => hm j hj T)
  obtain ⟨_,_,ha⟩ := control_exists
  have hx (n : ℕ) : kernelDx (Heat.remainder F n T) =
      fun t x => ∑ j ∈ Finset.Icc 2 n, part F (amplitudeW j T) j 1 t x := by
    funext t x
    exact (HasDerivAt.fun_sum (u := Finset.Icc 2 n) (fun j hj =>
      part_space h (ha j (Finset.mem_Icc.mp hj).1 T) j (by decide : 0+1 ≤ 2) t x)).deriv
  rcases hq with rfl|rfl|rfl|rfl|rfl
  · obtain ⟨M,hM,hm⟩ := correction_bound h hb hb' 0
    simpa only [TimeRegular.correction, iteratedDeriv_zero] using!
      sum_convergence hM (fun j hj => hm j hj T)
  · exact ht
  · obtain ⟨M,hM,hm⟩ := gradient_bound h hb hb' T 0
    simp only [iteratedDeriv_zero] at hm
    simp only [mixed,hx]
    exact sum_convergence hM hm
  · obtain ⟨M,hM,hm⟩ := gradient_bound h hb hb' T 1
    simp only [iteratedDeriv_one] at hm
    have he (n : ℕ) : mixed [.time,.space] (Heat.remainder F n T) =
        fun t x => ∑ j ∈ Finset.Icc 2 n, part F (deriv (amplitudeW j T)) j 1 t x := by
      simp only [mixed,hx]
      funext t x
      exact (HasDerivAt.fun_sum (u := Finset.Icc 2 n) (fun j hj =>
        gradient_dt h (ha j (Finset.mem_Icc.mp hj).1 T) j t x)).deriv
    simp_rw [he]
    exact sum_convergence hM hm
  obtain ⟨U,hU⟩ := ht
  have he (n : ℕ) : mixed [.space,.space] (Heat.remainder F n T) =
      kernelDt (Heat.remainder F n T) + kernelDt (truncPotential F n T) := by
    funext t x
    have hh := heat_remainder h n T t x
    change kernelDt (Heat.remainder F n T) t x - mixed [.space,.space] (Heat.remainder F n T) t x =
      -kernelDt (truncPotential F n T) t x at hh
    simp only [Pi.add_apply]
    linarith
  simp_rw [he]
  exact ⟨_, hU.add (primitive_dt_convergence h T hb hb').2⟩

/-- The difference Yᴺ = Qᴺ − Wᴺ. -/
def smoothDifference (F f : ℝ → ℝ) (K : Field) (T : ℝ) (n : ℕ) :=
  adjustedPotential F f K n T - truncPotential F n T

theorem smooth_difference (h : RealBump F f c) (hK : Remainder K) (T : ℝ) (n : ℕ) :
    ContDiff ℝ ∞ (smoothDifference F f K T n).uncurry :=
  ((h.smooth_heatPotential n T).sub
    (smooth_kernelConv hK.smooth (h.smooth_truncNoise n T).continuous T)).sub
      (h.smooth_truncPotential n T)

theorem adjusted_correction (h : RealBump F f c) (hK : Remainder K)
    (hk : BoundedPartials K) (T : ℝ) (hb : 1 < β) (hb' : β < 4/3) (q : List Axis)
    (hq : q = [] ∨ q = [.time] ∨ q = [.space] ∨ q = [.time,.space] ∨ q = [.space,.space]) :
    ∃ U : Field, HolderConvergence (fun n => mixed q (smoothDifference F f K T n)) U (2-β) := by
  let L := kernelDx (kernelDx K)
  obtain ⟨U,hU⟩ := full_correction h T hb hb' q hq
  have hc := hK.dx.dx.conv_convergence hk.dx.dx h T hb hb' q
  have he (n : ℕ) : mixed q (smoothDifference F f K T n) = mixed q (Heat.remainder F n T) +
      mixed q (kernelConv L (truncPotential F n T) T) := by
    have hu := heat_smooth_remainder h T n
    have hv := smooth_kernelConv hK.dx.dx.smooth (h.smooth_truncPotential n T).continuous T
    have hv' : ContDiff ℝ ∞ (-kernelConv L (truncPotential F n T) T).uncurry := hv.neg
    rw [smoothDifference, hK.correction h, ← sub_neg_eq_add, mixed_sub_smooth hu hv', mixed_neg,
      sub_neg_eq_add]
  simp_rw [he]
  exact ⟨_,hU.add hc⟩

/-- Uniform convergence of Yᴺ and its first spatial, second spatial and time
derivatives to actual derivatives of Y on the entire cylinder. -/
structure SchauderConvergence (g : ℕ → Field) (u : Field) (α : ℝ) : Prop where
  value : HolderConvergence g u α
  time : ∀ t x, HasDerivAt (fun s => u s x) (kernelDt u t x) t
  space : ∀ t x, HasDerivAt (u t) (kernelDx u t x) x
  space2 : ∀ t x, HasDerivAt (kernelDx u t) (kernelDx (kernelDx u) t x) x
  dt : HolderConvergence (fun n => kernelDt (g n)) (kernelDt u) α
  dx : HolderConvergence (fun n => kernelDx (g n)) (kernelDx u) α
  dxx : HolderConvergence (fun n => kernelDx (kernelDx (g n))) (kernelDx (kernelDx u)) α
  time_space : ∀ t x, HasDerivAt (fun s => kernelDx u s x) (kernelDt (kernelDx u) t x) t
  dtx : HolderConvergence (fun n => kernelDt (kernelDx (g n))) (kernelDt (kernelDx u)) α

theorem SchauderConvergence.of_mixed {g : ℕ → Field} {u : Field}
    (hs : ∀ n, ContDiff ℝ ∞ (g n).uncurry)
    (hv : ∀ t x, Tendsto (fun n => g n t x) atTop (𝓝 (u t x)))
    (hc : ∀ q : List Axis, q = [] ∨ q = [.time] ∨ q = [.space] ∨ q = [.time,.space] ∨
      q = [.space,.space] → ∃ U : Field, HolderConvergence (fun n => mixed q (g n)) U α) :
    SchauderConvergence g u α := by
  obtain ⟨U,hU⟩ := hc [] (.inl rfl)
  have he : U = u := funext fun t => funext fun x =>
    tendsto_nhds_unique (hU.pointwise t x) (hv t x)
  rw [← he]
  obtain ⟨_,ht⟩ := hc [.time] (.inr (.inl rfl))
  obtain ⟨_,hx⟩ := hc [.space] (.inr (.inr (.inl rfl)))
  obtain ⟨_,htx⟩ := hc [.time,.space] (.inr (.inr (.inr (.inl rfl))))
  obtain ⟨_,hxx⟩ := hc [.space,.space] (.inr (.inr (.inr (.inr rfl))))
  obtain ⟨ht',ht''⟩ := hU.dt hs ht
  obtain ⟨hx',hx''⟩ := hU.dx hs hx
  obtain ⟨hxx',hxx''⟩ := hx''.dx (fun n => (mixed_control (hs n) [.space]).1) hxx
  obtain ⟨htx',htx''⟩ := hx''.dt (fun n => (mixed_control (hs n) [.space]).1) htx
  exact ⟨hU,ht',hx',hxx',ht'',hx'',hxx'',htx',htx''⟩

theorem difference_convergence (h : RealBump F f c) (hK : Remainder K)
    (hk : BoundedPartials K) (T : ℝ) (hb : 1 < β) (hb' : β < 4/3) :
    SchauderConvergence (smoothDifference F f K T)
      ((adjustedLimit F f c K T).Q - spatialPotential F T) (2-β) :=
  .of_mixed (smooth_difference h hK T)
    (fun t x => (truncation_tendsto_potential h hK hk T t x).sub (h.tendsto_truncPotential T t x))
    (adjusted_correction h hK hk T hb hb')

/-- In the parabolic 2+α norm the gradient has temporal exponent
(1+α)/2. Here its time derivative also converges uniformly. -/
theorem SchauderConvergence.gradient_time {g : ℕ → Field} {u : Field}
    (hc : SchauderConvergence g u α) (hs : ∀ n, ContDiff ℝ ∞ (g n).uncurry)
    (ha : 0 ≤ α) (ha' : α ≤ 1) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ t s x,
      |(kernelDx (g n) - kernelDx u) t x - (kernelDx (g n) - kernelDx u) s x| ≤
        ε * |t-s| ^ ((1+α)/2) := by
  filter_upwards [hc.dx.close _ (half_pos he),hc.dtx.close _ he] with n hn hm t s x
  have hd : Differentiable ℝ (fun r => kernelDx (g n) r x) :=
    ((mixed_control (hs n) [.space]).1.differentiable (by simp)).comp
      (differentiable_id.prodMk (differentiable_const x))
  rcases le_total |t-s| 1 with h|h
  · have hh (r : ℝ) := (hd r).hasDerivAt.sub (hc.time_space r x)
    refine (abs_sub_le_of_bounded_deriv (fun r => (hh r).differentiableAt)
      (B := ε) (fun r => by rw [(hh r).deriv]; exact hm.bound r x) t s).trans ?_
    apply mul_le_mul_of_nonneg_left _ he.le
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_ge' (abs_nonneg _) h
      (by linarith : 0 ≤ (1+α)/2) (by linarith : (1+α)/2 ≤ 1)
  exact ((abs_sub _ _).trans (add_le_add (hn.bound t x) (hn.bound s x))).trans
    ((add_halves ε).le.trans (le_mul_of_one_le_right he.le (one_le_rpow h (by linarith))))

/-- The convergence statements in the proof of Proposition 3.2. The
convolution estimates are valid simultaneously for every partial derivative. -/
theorem spatial_schauder (h : RealBump F f c) (hK : Remainder K)
    (hk : BoundedPartials K) (T : ℝ) (hb : 1 < β) (hb' : β < 4/3) :
    HolderConvergence (fun n => truncPotential F n T) (spatialPotential F T) (2-β) ∧
    HolderConvergence (fun n => kernelDt (truncPotential F n T))
      (kernelDt (spatialPotential F T)) (2-β) ∧
    (∀ q : List Axis,
      HolderConvergence (fun n => mixed q (kernelConv (scalarHeat K) (truncPotential F n T) T))
        (mixed q (kernelConv (scalarHeat K) (spatialPotential F T) T)) (2-β) ∧
      HolderConvergence (fun n => mixed q (kernelConv K (truncNoise f n T) T))
        (mixed q (-kernelConv (kernelDx (kernelDx K)) (spatialPotential F T) T)) (2-β)) ∧
    SchauderConvergence (smoothDifference F f K T)
      ((adjustedLimit F f c K T).Q - spatialPotential F T) (2-β) := by
  refine ⟨primitive_convergence h T hb hb',(primitive_dt_convergence h T hb hb').2,
    ?_,difference_convergence h hK hk T hb hb'⟩
  intro q
  refine ⟨hK.heat.conv_convergence (hk.heat hK) h T hb hb' q, ?_⟩
  have hc := hK.dx.dx.conv_convergence hk.dx.dx h T hb hb' q
  simp only [hK.conv_noise h,mixed_neg]
  exact hc.neg

end GPAM.Six
