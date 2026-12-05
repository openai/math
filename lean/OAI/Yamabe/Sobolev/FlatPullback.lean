module
public import OAI.Yamabe.Sobolev.WeightedModes
public import OAI.Yamabe.Sobolev.EvalDefs
public import Mathlib.Analysis.Calculus.ContDiff.Basic
import OAI.Yamabe.Sobolev.FlatPullbackTransport
import OAI.Yamabe.Sobolev.Eval
import OAI.Yamabe.Sobolev.ModeDerivatives
import OAI.Yamabe.Sobolev.HartleyPartialDerivatives
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

namespace OAI

/-!
# Local pullback at fixed submersions

For integer order m above critical, composition with a local C^m
submersion lifts to a continuous linear map on the torus Sobolev models
(`Modes.exists_pull`).

First pull back at order zero, with cutoff supported where there is a
measure distortion bound. Then inductively construct a pullback at the
next order by specifying the would-be derivative (inducting also on
related cutoffs). It suffices to verify this recursion on smooth inputs,
where we have classical derivatives. Finally pass from smooth modes to
all modes by summation.
-/

open Filter Set MeasureTheory Topology Yamabe.Manifolds
open scoped ContDiff Real

namespace Yamabe.Sobolev
noncomputable section

local notation "T" => UnitAddTorus

namespace FixedPullback

variable {ι : Type*} [Fintype ι]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {j : ℕ}

private lemma continuous_of_wrap {X : Type*} [TopologicalSpace X]
    {f : T ι → X} (hc : Continuous (f ∘ torusQuotient)) :
    Continuous f := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  have c : ContinuousAt (fun y => torusLog x + torusLog (y - x)) x :=
    continuousAt_const.add
      ((continuousAt_torusLog (by norm_num)).comp (continuousAt_id.sub continuousAt_const))
  simpa [Function.comp_def, torusQuotient_add] using hc.continuousAt.comp c

/-! Elementary periodic calculus in the coordinates of the covering. -/

private def jac (f : T ι → E) (x : T ι) :=
  fderiv ℝ (fun z => f (x + torusQuotient z)) 0

private lemma jac_wrap (f : T ι → E) (y : ι → ℝ) :
    jac f (torusQuotient y) = fderiv ℝ (f ∘ torusQuotient) y := by
  simpa [jac, ← torusQuotient_add, Function.comp_def] using
    (fderiv_comp_add_left (𝕜 := ℝ) (x := 0) (f := f ∘ torusQuotient) y)

private lemma smooth_jac {f : T ι → E}
    (h : ContDiff ℝ (j + 1) (f ∘ torusQuotient)) :
    ContDiff ℝ j (jac f ∘ torusQuotient) := by
  rw [show jac f ∘ torusQuotient = _ from funext (jac_wrap f)]
  exact h.fderiv_right le_rfl

private lemma hasJac_wrap {f : T ι → E}
    (h : Differentiable ℝ (f ∘ torusQuotient)) (y) :
    HasFDerivAt (f ∘ torusQuotient) (jac f (torusQuotient y)) y :=
  jac_wrap f y ▸ (h y).hasFDerivAt

private lemma hasJac {f : T ι → E}
    (h : Differentiable ℝ (f ∘ torusQuotient)) (x) :
    HasFDerivAt (fun z => f (x + torusQuotient z)) (jac f x) 0 := by
  suffices DifferentiableAt ℝ (fun z => f (x + torusQuotient z)) 0 from this.hasFDerivAt
  obtain ⟨y, rfl⟩ := torusQuotient_surjective x
  simp_rw [← torusQuotient_add]
  exact (h _).comp _ ((differentiableAt_const _).add differentiableAt_id)

section Partials

variable [DecidableEq ι]

private def pd (f : T ι → E) (i : ι) (x : T ι) : E :=
  jac f x (Pi.single i 1)

private lemma smooth_pd {f : T ι → E} (h : ContDiff ℝ (j + 1) (f ∘ torusQuotient)) (i) :
    ContDiff ℝ j (pd f i ∘ torusQuotient) :=
  (smooth_jac h).clm_apply contDiff_const

omit [Fintype ι] in
private lemma tsupport_pd (f : T ι → E) (i) :
    tsupport (pd f i) ⊆ tsupport f := by
  refine closure_minimal ?_ (isClosed_tsupport _)
  intro x hx
  by_contra hn
  have ht : Tendsto (fun z => x + torusQuotient z) (𝓝 0) (𝓝 x) := by
    simpa [ContinuousAt] using! (continuous_const (y := x)).add continuous_torusQuotient
      |>.continuousAt (x := 0)
  have h : (fun z => f (x + torusQuotient z)) =ᶠ[𝓝 0] 0 :=
    ht.eventually (notMem_tsupport_iff_eventuallyEq.mp hn)
  exact hx (by simp [pd, jac, h.fderiv_eq])

private lemma hasPd {f : T ι → E}
    (h : ContDiff ℝ (j + 1) (f ∘ torusQuotient)) (i) (x) :
    HasDerivAt (fun r : ℝ => f (x + torusQuotient (Pi.single i r))) (pd f i x) 0 := by
  have hf : HasFDerivAt (fun z => f (x + torusQuotient z)) (jac f x) (Pi.single i 0) := by
    rw [Pi.single_zero]
    exact hasJac (h.differentiable (by simp)) x
  exact hf.comp_hasDerivAt _
    (ContinuousLinearMap.single ℝ (fun _ : ι => ℝ) i).hasFDerivAt.hasDerivAt

private lemma jac_apply (f : T ι → E) (x : T ι) (v : ι → ℝ) :
    jac f x v = ∑ i, v i • pd f i x := by
  unfold pd
  simp_rw [← map_smul, ← map_sum]
  refine congrArg (jac f x) ?_
  ext i
  simp [Finset.sum_apply, Pi.single_apply]

end Partials

variable {κ : Type*} [Fintype κ]

private def pull (F : T ι → κ → ℝ) (χ : T ι → ℝ) (v : T κ → E) (x : T ι) : E :=
  χ x • v (torusQuotient (F x))

section

variable [DecidableEq ι] [DecidableEq κ]
  {F : T ι → κ → ℝ} {χ : T ι → ℝ}

private def weight (F : T ι → κ → ℝ) (χ : T ι → ℝ)
    (i : ι) (k : κ) (x : T ι) : ℝ := χ x * pd F i x k

omit [DecidableEq κ] in
private lemma smooth_weight
    (hF : ContDiff ℝ (j + 1) (F ∘ torusQuotient)) (hχ : ContDiff ℝ (j + 1) (χ ∘ torusQuotient))
    (i : ι) (k : κ) :
    ContDiff ℝ j (weight F χ i k ∘ torusQuotient) :=
  (hχ.of_le (by simp)).mul ((contDiff_apply ℝ ℝ k).comp (smooth_pd hF i))

omit [DecidableEq κ] [Fintype ι] in
private lemma tsupport_weight (i : ι) (k : κ) :
    tsupport (weight F χ i k) ⊆ tsupport χ :=
  closure_mono (fun x hx h => hx (by simp [weight, h]))

private lemma hasDerivAt_pull
    (hF : ContDiff ℝ (j + 1) (F ∘ torusQuotient)) (hχ : ContDiff ℝ (j + 1) (χ ∘ torusQuotient))
    {v : T κ → E} (hv : ContDiff ℝ (j + 1) (v ∘ torusQuotient)) (i : ι) (x : T ι) :
    HasDerivAt (fun r : ℝ => pull F χ v (x + torusQuotient (Pi.single i r)))
      (pull F (pd χ i) v x + ∑ k, pull F (weight F χ i k) (pd v k) x) 0 := by
  have h := (hasJac_wrap (hv.differentiable (by simp)) _).comp_hasDerivAt 0 (hasPd hF i x)
  rw [add_comm (pull _ _ _ _)]
  simpa [pull, Function.comp_def, jac_apply, Finset.smul_sum, weight, smul_smul] using!
    (hasPd hχ i x).smul h

end

/-! Compatibility of modes with continuous representatives. -/

open Modes

variable {s t : ℝ}

private def Rep (a : Modes ι E s) (v : T ι → E) : Prop :=
  Continuous v ∧ a.coef = hartleyCoefficient v

section

variable {a b : Modes ι E s} {v w : T ι → E}

private lemma rep_zero : Rep (0 : Modes ι E s) 0 :=
  ⟨continuous_const, by rw [coef_zero, hartleyCoefficient_zero]⟩

private lemma Rep.add (hv : Rep a v) (hw : Rep b w) :
    Rep (a + b) (fun x => v x + w x) := by
  change Rep _ (v + w)
  exact ⟨hv.1.add hw.1, by rw [coef_add, hv.2, hw.2, hartleyCoefficient_add hv.1 hw.1]⟩

private lemma rep_sum {K : Type*} {a : K → Modes ι E s} {v : K → T ι → E}
    (h : ∀ k, Rep (a k) (v k)) (S : Finset K) :
    Rep (∑ k ∈ S, a k) (fun x => ∑ k ∈ S, v k x) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact rep_zero
  | @insert k S hS ih =>
    simp only [Finset.sum_insert hS]
    exact (h k).add ih

private lemma Rep.down (hv : Rep a v) (hle : t ≤ s) :
    Rep (lower hle a) v :=
  ⟨hv.1, by rw [coef_lower, hv.2]⟩

variable [DecidableEq ι]

private lemma Rep.deriv (hv : Rep a v) (hc : ContDiff ℝ (j + 1) (v ∘ torusQuotient))
    (hle : t + 1 ≤ s) (i : ι) :
    Rep (derivative hle i a) (pd v i) := by
  have h := continuous_of_wrap (smooth_pd hc i).continuous
  refine ⟨h, funext fun n => ?_⟩
  rw [coef_derivative, hv.2]
  exact (hartleyCoefficient_partial i hv.1 h (hasPd hc i) n).symm

private lemma Rep.ungraph (hv : Rep a v) (hle : t ≤ s + 1)
    {b : ι → Modes ι E s} {w : ι → T ι → E} (hw : ∀ i, Rep (b i) (w i))
    (hd : ∀ i x, HasDerivAt (fun r : ℝ => v (x + torusQuotient (Pi.single i r))) (w i x) 0) :
    Rep (Modes.ungraph hle (a, b)) v := by
  refine ⟨hv.1, (coef_ungraph _ _ _ ?_).trans hv.2⟩
  intro i n
  rw [(hw i).2, hv.2]
  exact hartleyCoefficient_partial i hv.1 (hw i).1 (hd i) n

end

/-! The induction step. -/

/-- Existence of a lift valid on smooth functions. We parameterize by
the same integer order twice, as a smoothness and a Sobolev order. -/
private def HasLift (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : T ι → κ → ℝ) (V : Set (T ι)) (n : ℕ∞ω) (s : ℝ) : Prop :=
  ∀ χ : T ι → ℝ, ContDiff ℝ n (χ ∘ torusQuotient) → tsupport χ ⊆ V →
    ∃ L : Modes κ E s →L[ℝ] Modes ι E s,
      ∀ a v, Rep a v → ContDiff ℝ n (v ∘ torusQuotient) → Rep (L a) (pull F χ v)

variable {F : T ι → κ → ℝ} {V : Set (T ι)}

/-- Build the lift at level s+1.
The operators L, D_i, R_{ik} implement the order-s pullback with
cutoffs respectively χ, ∂_i χ, χ ∂_i F_k. Thus the order-s vector M_i a
represents the i-th derivative of L a for smooth inputs. The graph
criterion then gives the desired map into order s+1 directly. -/
private lemma lift_succ
    (hF : ContDiff ℝ (j + 1) (F ∘ torusQuotient)) (ih : HasLift E F V j s) :
    HasLift E F V (j + 1) (s + 1) := by
  classical
  intro χ hc hχ
  have hj : (j : ℕ∞ω) ≤ j + 1 := by simp
  have hs : s ≤ s + 1 := by simp
  obtain ⟨L, hL⟩ := ih χ (hc.of_le hj) hχ
  choose D hD using fun i =>
    ih _ (smooth_pd hc i) ((tsupport_pd _ _).trans hχ)
  choose R hR using fun i k =>
    ih _ (smooth_weight hF hc i k) ((tsupport_weight _ _).trans hχ)
  let M (i) : Modes κ E (s + 1) →L[ℝ] Modes ι E s :=
    (D i).comp (lower hs) + ∑ k, (R i k).comp (derivative le_rfl k)
  let A : Modes κ E (s + 1) →L[ℝ] Modes ι E (s + 1) :=
    (ungraph le_rfl).comp ((L.comp (lower hs)).prod (ContinuousLinearMap.pi M))
  refine ⟨A, ?_⟩
  intro a v ha hv
  have lv := hL _ _ (ha.down hs) (hv.of_le hj)
  let w (i : ι) (x : T ι) := pull F (pd χ i) v x +
      ∑ k, pull F (weight F χ i k) (pd v k) x
  have hw (i) : Rep (M i a) (w i) := by
    simp only [M, add_apply, sum_apply, ContinuousLinearMap.comp_apply]
    exact (hD i _ _ (ha.down hs) (hv.of_le hj)).add (rep_sum
      (fun k => hR i k _ _ (ha.deriv hv le_rfl k) (smooth_pd hv k)) Finset.univ)
  exact lv.ungraph le_rfl hw (hasDerivAt_pull hF hc hv)

/-! Base case and induction. -/

variable [FiniteDimensional ℝ E]

private lemma rep_single (n : ι → ℤ) (e : E) :
    Rep (single (s := s) n e) (fun x => cas n x • e) := by
  refine ⟨(continuous_cas n).smul continuous_const, funext fun m => ?_⟩
  classical
  rw [hartleyCoefficient_smul_const]
  by_cases h : m = n
  · simp [hartleyCoefficient_cas, h]
  · simp [hartleyCoefficient_cas, h, coef_single_of_ne h]

private lemma Rep.eq_mode {a : Modes ι E 0} {v : T ι → E} (h : Rep a v) :
    modeOfL (⟨v, h.1⟩ : C(T ι, E)) = a :=
  coef_injective ((coef_modeOfL _).trans h.2.symm)

private lemma dense_mode :
    DenseRange (modeOfL (ι := ι) (E := E)) := by
  intro a
  apply mem_closure_of_tendsto a.hasSum_single
  refine .of_forall fun S => ?_
  exact (LinearMap.range modeOfL.toLinearMap).sum_mem
    (fun n _ => ⟨_, (rep_single n (a.coef n)).eq_mode⟩)

private def Distortion (F : T ι → κ → ℝ) (V : Set (T ι)) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ v : T κ → ℝ, Continuous v → (∀ y, 0 ≤ v y) →
    ∫ x in V, v (torusQuotient (F x)) ≤ C * ∫ y, v y

private lemma lift_zero (hF : Continuous F)
    (hV : IsOpen V) (hd : Distortion F V) : HasLift E F V 0 0 := by
  intro χ hc hχ
  obtain ⟨C, hc0, hc1⟩ := parseval_comparison_modes κ E
  obtain ⟨D, hd0, hd1⟩ := parseval_comparison_modes ι E
  obtain ⟨L, hL⟩ := exists_pull_l2 _ (continuous_torusQuotient.comp hF)
    volume volume modeOfL modeOfL dense_mode
    ⟨C, hc0, fun a => (hc1 a.continuous (coef_modeOfL a)).2⟩
    ⟨D, hd0, fun a => (hd1 a.continuous (coef_modeOfL a)).1⟩
    hV.measurableSet hd χ (continuous_of_wrap hc.continuous) hχ
  refine ⟨L, fun a v ha _ => ?_⟩
  obtain ⟨b, hb, eq⟩ := hL ⟨v, ha.1⟩
  rw [ha.eq_mode] at eq
  rw [eq, show pull F χ v = b from (funext hb).symm]
  exact ⟨b.continuous, coef_modeOfL b⟩

private lemma hasLift (hF : ContDiff ℝ j (F ∘ torusQuotient))
    (hV : IsOpen V) (hd : Distortion F V) : HasLift E F V j j := by
  induction j with
  | zero =>
    rw [Nat.cast_zero, Nat.cast_zero]
    exact lift_zero (continuous_of_wrap hF.continuous) hV hd
  | succ j ih =>
    rw [Nat.cast_succ] at hF
    rw [Nat.cast_succ, Nat.cast_succ]
    exact lift_succ hF (ih (hF.of_le (by simp)))

/-! Passing to all modes and local germs. -/

private lemma hasSum_eval {I : Type*} (hs : (Fintype.card ι : ℝ) / 2 < s)
    {a : I → Modes ι E s} {u : Modes ι E s} (h : HasSum a u) (x : T ι) :
    HasSum (fun i => (a i).eval x) (u.eval x) := by
  simpa using ((ContinuousMap.evalCLM ℝ x).hasSum ((toContinuous hs).hasSum h))

private lemma cas_smooth (n : ι → ℤ) :
    ContDiff ℝ j (cas n ∘ torusQuotient) := by
  simp only [Function.comp_def, cas_twrap]
  fun_prop

private lemma exists_distortion (hc : ContDiff ℝ 1 (F ∘ torusQuotient))
    (z : ι → ℝ) (hs : Function.Surjective (fderiv ℝ (F ∘ torusQuotient) z)) :
    ∃ W ∈ 𝓝 (torusQuotient z), IsOpen W ∧ Distortion F W := by
  rw [← jac_wrap] at hs
  have hj : Continuous (jac F) := continuous_of_wrap
    (smooth_jac (j := 0) (by simpa using hc)).continuous
  obtain ⟨U, hU, W, hW, _, ho, C, hC, h⟩ := PullTransport.transport (fun _ : Unit => F)
    (fun _ => jac F) ((continuous_of_wrap hc.continuous).comp continuous_snd)
    (hj.comp continuous_snd) (fun _ => hasJac (hc.differentiable (by simp))) () _ hs
  exact ⟨W, hW, ho, C, hC, h () (mem_of_mem_nhds hU)⟩

private lemma exists_pull_periodic
    (hi : (Fintype.card ι : ℝ) / 2 < j) (hk : (Fintype.card κ : ℝ) / 2 < j)
    (hF : ContDiff ℝ j (F ∘ torusQuotient))
    (z : ι → ℝ) (hs : Function.Surjective (fderiv ℝ (F ∘ torusQuotient) z)) :
    ∃ L : Modes κ E j →L[ℝ] Modes ι E j,
      ∀ᶠ x in 𝓝 (torusQuotient z), ∀ a, (L a).eval x = a.eval (torusQuotient (F x)) := by
  have hj : 0 < (j : ℝ) := lt_of_le_of_lt (by positivity) hi
  have hj' : 1 ≤ j := Nat.succ_le_of_lt (by exact_mod_cast hj)
  obtain ⟨W, hW, ho, hd⟩ := exists_distortion (hF.of_le (by exact_mod_cast hj')) z hs
  obtain ⟨χ, eχ, hχ, hc⟩ := exists_localCut hW
  obtain ⟨L, hL⟩ := hasLift (E := E) hF ho hd χ (hc.of_le (WithTop.coe_le_coe.mpr le_top)) hχ
  refine ⟨L, ?_⟩
  filter_upwards [eχ] with x hx
  intro a
  refine (hasSum_eval hi (L.hasSum a.hasSum_single) x).unique ?_
  have e (n : κ → ℤ) (u : E) :
      (L (single n u)).eval x = (single (s := (j : ℝ)) n u).eval (torusQuotient (F x)) := by
    have hr := rep_single (s := (j : ℝ)) n u
    have hl := hL _ _ hr ((cas_smooth n).smul contDiff_const)
    rw [Modes.eval_eq hi hl.1 hl.2, Modes.eval_eq hk hr.1 hr.2]
    simp [pull, hx]
  simp_rw [e]
  exact hasSum_eval hk a.hasSum_single _

end FixedPullback

/-- Local pullback on integer-order Sobolev spaces, above both critical
indices. The only nondegeneracy required is surjectivity of the derivative
at the point. -/
public theorem Modes.exists_pull {ι κ : Type*} [Fintype ι] [Fintype κ]
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {m : ℕ} (hi : (Fintype.card ι : ℝ) / 2 < m) (hk : (Fintype.card κ : ℝ) / 2 < m)
    (f : (ι → ℝ) → (κ → ℝ)) (z : ι → ℝ)
    (hc : ContDiffAt ℝ m f z) (hs : Function.Surjective (fderiv ℝ f z)) :
    ∃ L : Modes κ E m →L[ℝ] Modes ι E m,
      ∀ᶠ x in 𝓝 z, ∀ v, (L v).eval (torusQuotient x) = v.eval (torusQuotient (f x)) := by
  obtain ⟨F, hF, e⟩ := exists_extend_periodic hc
  rw [← e.fderiv_eq] at hs
  obtain ⟨L, h⟩ := FixedPullback.exists_pull_periodic (E := E) hi hk hF z hs
  refine ⟨L, ?_⟩
  filter_upwards [continuous_torusQuotient.continuousAt.eventually h, e] with x hx ex
  intro v
  rw [← ex]
  exact hx v

end
end Yamabe.Sobolev

end OAI
