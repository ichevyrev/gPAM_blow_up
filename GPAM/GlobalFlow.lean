module

public import GPAM.GlobalReaction
import all GPAM.MildUnique
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Global periodic solutions for bounded Lipschitz reactions

The fixed point lives in a closed subspace of the bounded continuous functions.
At time t ≥ 0 this space stores exp(−2Lt) times the physical solution.
Thus there is a single fixed point on the whole half-line.
-/

noncomputable section
open Real Set MeasureTheory Filter BoundedContinuousFunction
open scoped NNReal ContDiff
namespace GPAM
namespace Flow

private abbrev Space := BoundedContinuousFunction (ℝ × ℝ) ℂ

private def periodic : Set Space :=
  {u | ∀ t x : ℝ, u (t,x+2*π) = u (t,x)}

private theorem periodic_closed : IsClosed periodic := by
  have he : periodic = ⋂ t : ℝ, ⋂ x : ℝ, {u : Space | u (t,x+2*π) = u (t,x)} := by
    ext u
    simp [periodic]
  rw [he]
  exact isClosed_iInter fun t => isClosed_iInter fun x => isClosed_eq
    (evalCLM ℝ (β := ℂ) (t,x+2*π)).continuous (evalCLM ℝ (β := ℂ) (t,x)).continuous

private abbrev Path := ↥periodic

private def state (k : ℝ) (u : Path) (t x : ℝ) := exp (k*t) • u.val (t,x)

private def source (F : ℝ → ℝ → ℂ → ℂ) (k : ℝ) (u : Path) (t x : ℝ) :=
  F t x (state k u t x)

variable {F : ℝ → ℝ → ℂ → ℂ} {a : ℝ → ℂ} {k B L A : ℝ}

private theorem state_cont (k : ℝ) (u : Path) : Continuous (state k u).uncurry :=
  (continuous_exp.comp (continuous_const.mul continuous_fst)).smul u.val.continuous

private theorem src_cont (h : ReactionBounds F B L) (k : ℝ) (u : Path) :
    Continuous (source F k u).uncurry :=
  h.continuous.comp (continuous_id.prodMk (state_cont k u))

private theorem src_per (h : ReactionBounds F B L) (k : ℝ) (u : Path) (t : ℝ) :
    Function.Periodic (source F k u t) (2*π) := by
  intro x
  simp only [source,state,h.periodic t x,u.property t x]

private theorem avg_cont {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {f : X → ℝ → ℂ} {t x : X → ℝ} (ht : Continuous t) (hx : Continuous x)
    (hf : Continuous f.uncurry) (hb : ∀ p y, ‖f p y‖ ≤ B) :
    Continuous (fun p => heatAverage (t p) (f p) (x p)) := by
  unfold heatAverage
  refine continuous_of_dominated ?_ ?_ (density_integrable.mul_const B)
    (Eventually.of_forall ?_)
  · intro p
    have hc : Continuous (fun z => (p,x p + 2 * √(t p) * z)) := by fun_prop
    exact (density_continuous.smul (hf.comp hc)).aestronglyMeasurable
  · intro p
    refine Eventually.of_forall fun z => ?_
    rw [norm_density_smul]
    exact mul_le_mul_of_nonneg_left (hb _ _) (density_pos _).le
  intro z
  have hc : Continuous (fun p => (p,x p + 2 * √(t p) * z)) := by fun_prop
  exact (continuous_const (y := density z)).smul (hf.comp hc)

private theorem avg_periodic {f : ℝ → ℂ} (hp : Function.Periodic f (2*π)) (t : ℝ) :
    Function.Periodic (heatAverage t f) (2*π) := by
  intro x
  unfold heatAverage
  exact integral_congr_ae (Eventually.of_forall fun z => by
    simp only [add_right_comm x (2*π),hp _])

private theorem avg_bound {f : ℝ → ℂ} (hb : ∀ y, ‖f y‖ ≤ B) (t x : ℝ) :
    ‖heatAverage t f x‖ ≤ B := by
  refine (norm_integral_le_of_norm_le (density_integrable.mul_const B)
    (Eventually.of_forall ?_)).trans_eq ?_
  · intro z
    rw [norm_density_smul]
    exact mul_le_mul_of_nonneg_left (hb _) (density_pos _).le
  rw [integral_mul_const,density_mass,one_mul]

private def step (a : ℝ → ℂ) (F : ℝ → ℝ → ℂ → ℂ) (k : ℝ) (u : Path)
    (p : ℝ × ℝ) : ℂ :=
  let t := max p.1 0
  exp (-(k*t)) • (heatAverage t a p.2 +
    ∫ s in (0:ℝ)..t, heatAverage (t-s) (source F k u s) p.2)

private theorem step_cont (h : ReactionBounds F B L) (ha : Continuous a)
    (hb : ∀ x, ‖a x‖ ≤ A) (k : ℝ) (u : Path) : Continuous (step a F k u) := by
  have ht : Continuous (fun p : ℝ × ℝ => max p.1 0) := by fun_prop
  have hv := avg_cont (f := fun (_ : ℝ × ℝ) => a) ht continuous_snd
    (ha.comp continuous_snd) (fun _ => hb)
  let f (p : ℝ × ℝ) (s : ℝ) := heatAverage (max p.1 0-s) (source F k u s) p.2
  have hf : Continuous f.uncurry :=
    avg_cont (f := fun p : (ℝ × ℝ) × ℝ => source F k u p.2)
      ((ht.comp continuous_fst).sub continuous_snd) (continuous_snd.comp continuous_fst)
      ((src_cont h k u).comp (continuous_fst.snd.prodMk continuous_snd))
      (fun p y => h.bound _ _ _)
  exact (continuous_exp.comp (continuous_const.mul ht).neg).smul
    (hv.add (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hf ht))

private theorem step_bound (h : ReactionBounds F B L) (hb : ∀ x, ‖a x‖ ≤ A)
    (u : Path) (p : ℝ × ℝ) : ‖step a F (2*L) u p‖ ≤ A+B := by
  let t := max p.1 0
  let k := 2*L
  have ht : 0 ≤ t := le_max_right ..
  have hk : 1 ≤ k := by unfold k; linarith [h.lip_pos]
  have hi := Mild.integral_bound (k := k) (M := B) (F := fun s =>
    heatAverage (t-s) (source F k u s) p.2) ht (by
      intro s hs
      refine (avg_bound (fun y => h.bound s y (state k u s y)) _ _).trans ?_
      exact le_mul_of_one_le_left h.bound_pos
        (one_le_mul_of_one_le_of_one_le hk (one_le_exp (mul_nonneg (by linarith) hs.1))))
  have he := one_le_exp (mul_nonneg (show 0 ≤ k by linarith) ht)
  unfold step
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (exp_pos _),exp_neg,inv_mul_le_iff₀ (exp_pos _)]
  refine (norm_add_le ..).trans ((add_le_add (avg_bound hb t p.2) hi).trans ?_)
  change A + (exp (k*t)*B-B) ≤ exp (k*t)*(A+B)
  nlinarith [h.bound_pos,(norm_nonneg _).trans (hb 0)]

private def op (h : ReactionBounds F B L) (ha : Continuous a)
    (hp : Function.Periodic a (2*π)) (hb : ∀ x, ‖a x‖ ≤ A) (u : Path) : Path :=
  ⟨mkOfBound ⟨step a F (2*L) u,step_cont h ha hb _ _⟩ (2*(A+B))
    (dist_le_two_norm' (step_bound h hb u)),by
      intro t x
      change step a F (2*L) u (t,x+2*π) = step a F (2*L) u (t,x)
      simp only [step,avg_periodic hp _ x,avg_periodic (src_per h _ u _) _ x]⟩

private theorem delta_source (h : ReactionBounds F B L) (u v : Path) (s t x : ℝ) :
    ‖heatAverage (t-s) (source F (2*L) u s) x - heatAverage (t-s) (source F (2*L) v s) x‖ ≤
      2*L * exp (2*L*s) * (dist u v / 2) := by
  have hc (w : Path) : Continuous (source F (2*L) w s) :=
    (src_cont h _ w).comp (continuous_const.prodMk continuous_id)
  refine heatAverage_dist (hc u) (hc v) (src_per h _ u s) (src_per h _ v s) (fun y => ?_) _ _
  refine (h.lip s y (state (2*L) u s y) (state (2*L) v s y)).trans ?_
  rw [state,state,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
  have he : ‖u.val (s,y) - v.val (s,y)‖ ≤ dist u v := by
    rw [← dist_eq_norm]
    exact dist_coe_le_dist _
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he (exp_pos _).le)
    (by linarith [h.lip_pos] : 0 ≤ L)).trans_eq (by ring)

private theorem contraction (h : ReactionBounds F B L) (ha : Continuous a)
    (hp : Function.Periodic a (2*π)) (hb : ∀ x, ‖a x‖ ≤ A) :
    ContractingWith (1/2) (op h ha hp hb) := by
  refine ⟨by norm_num, lipschitzWith_iff_dist_le_mul.mpr fun u v => ?_⟩
  apply BoundedContinuousFunction.dist_le_iff_of_nonempty.mpr
  intro p
  let t := max p.1 0
  have ht : 0 ≤ t := le_max_right ..
  have hi (w : Path) := (heatAverage_continuous (b := t) (src_cont h (2*L) w).continuousOn
    (fun s _ => src_per h _ w s) p.2).intervalIntegrable_of_Icc (μ := volume) ht
  change dist (step a F (2*L) u p) (step a F (2*L) v p) ≤ _
  simp only [step,dist_eq_norm,← smul_sub,add_sub_add_left_eq_sub]
  rw [← intervalIntegral.integral_sub (hi u) (hi v),norm_smul,Real.norm_eq_abs,
    abs_of_pos (exp_pos _),exp_neg,inv_mul_le_iff₀ (exp_pos _)]
  refine (Mild.integral_bound ht (fun s _ => delta_source h u v s t p.2)).trans ?_
  push_cast
  change exp (2*L*t) * (dist u v / 2) - dist u v / 2 ≤ exp (2*L*t) * (1/2 * dist u v)
  linarith [dist_nonneg (x := u) (y := v)]

/-- A single continuous periodic trajectory solves the equation on all
positive time intervals, including the trace at zero. -/
public theorem exists_global (h : ReactionBounds F B L) (ha : Continuous a)
    (hp : Function.Periodic a (2*π)) :
    ∃ u : ℝ → ℝ → ℂ, u 0 = a ∧ ∀ S : ℝ, Mild u S a (fun t x => F t x (u t x)) := by
  obtain ⟨A,_,hA⟩ := (hp.isBounded_of_continuous two_pi_pos.ne' ha).exists_pos_norm_le
  have hb (x : ℝ) : ‖a x‖ ≤ A := hA _ ⟨x,rfl⟩
  let : IsClosed periodic := periodic_closed
  let : Nonempty Path := ⟨⟨0,fun _ _ => rfl⟩⟩
  have hc := contraction h ha hp hb
  let v := hc.fixedPoint (op h ha hp hb)
  have he : op h ha hp hb v = v := hc.fixedPoint_isFixedPt
  have hm (t : ℝ) (ht : 0 ≤ t) (x : ℝ) :
      state (2*L) v t x = heatAverage t a x +
        ∫ s in (0:ℝ)..t, heatAverage (t-s) (source F (2*L) v s) x := by
    have e : step a F (2*L) v (t,x) = v.val (t,x) :=
      congrArg (fun w : Path => w.val (t,x)) he
    unfold state
    rw [← e]
    simp only [step,max_eq_left ht,smul_smul,exp_neg,mul_inv_cancel₀ (exp_pos _).ne',one_smul]
  refine ⟨state (2*L) v, funext (fun x => by simpa using hm 0 le_rfl x),
    fun S => ⟨(state_cont _ _).continuousOn,fun t _ x => ?_,fun t ht => hm t ht.1⟩⟩
  rw [state,state,v.property]

end Flow
end GPAM
