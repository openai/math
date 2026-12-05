module

public import OAI.Yamabe.Manifolds.Space.Smoothness
public import OAI.Yamabe.Sobolev.WeightedModes
public import OAI.Yamabe.Sobolev.EvalDefs
import OAI.Yamabe.Manifolds.Parametric.Curry
import OAI.Yamabe.Sobolev.Product
import OAI.Yamabe.Sobolev.SobolevEmbedding
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

namespace OAI

/-!
# Local superposition in high regularity

The key nonlinear operation for the Mix calculus. Given a pointwise germ fit
by a C^{k+m} formula, we produce a corresponding operator on H^m maps with
C^k regularity (`superpose_local`). We use only the high regularity case
m > d/2 + 1. The formula may depend on parameters, in the Manifolds sense.

In the proof we extend the formula in the finite-dimensional input by
pre-composing with a smooth cut-off. The task is then to show C^k of the
superposition operator (on this extended domain). We first land in H^0 via
the continuous functions, then induct through the Sobolev orders, using
that multiplying an H^j section by an H^{m-1} section preserves H^j for
0 ≤ j ≤ m-1.
-/

noncomputable section
open Yamabe.Manifolds Set Filter Topology

namespace Yamabe.Sobolev

universe ui ub ua ue uf
variable {ι : Type ui} [Fintype ι]
variable {E : Type ue} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {F : Type uf} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
variable {B : Type ub} [TopologicalSpace B]
variable {A : Type ua} [NormedAddCommGroup A] [NormedSpace ℝ A]
variable {k m j : ℕ}

namespace Superposition

-- Goal of induction, with order j ≤ m and output space F both varying.
variable (ι E F B A) in
private def Step (k m j : ℕ) : Prop :=
  (Fintype.card ι : ℝ) / 2 + 1 < m → j ≤ m →
  ∀ f : B → A × E → F,
    ∃ g : B → A × Modes ι E m → Modes ι F j,
      ∀ b a, (∀ e, Parametric (k + j) f b (a, e)) → ∀ u : Modes ι E m,
        Parametric k g b (a, u) ∧
        Continuous (fun t => f b (a, u.eval t)) ∧
        (g b (a, u)).coef = hartleyCoefficient (fun t => f b (a, u.eval t))

private theorem pc_eval {n : ℕ∞} {r : ℝ} (hr : (Fintype.card ι : ℝ) / 2 < r)
    (bt : B × UnitAddTorus ι) (au : A × Modes ι E r) :
    Parametric n (fun (q : B × UnitAddTorus ι) (z : A × Modes ι E r) =>
      (z.1, z.2.eval q.2)) bt au := by
  refine (Parametric.of_contDiff contDiff_fst).prodMk ?_
  have hp : Parametric n (fun q (_ : A × Modes ι E r) =>
      Modes.evalAt (E := E) hr q.2) bt au :=
    Parametric.param (Eventually.of_forall fun _ =>
      ((Modes.continuous_evalAt hr).comp continuous_snd).continuousAt)
  simp_rw [← Modes.evalAt_apply hr]
  exact (Parametric.of_contDiff (contDiff_fst.clm_apply contDiff_snd)).comp
      (hp.prodMk (Parametric.of_contDiff contDiff_snd))

private theorem zero : Step ι E F B A k m 0 := by
  intro hm _ f
  have hr : (Fintype.card ι : ℝ) / 2 < m := by linarith
  rw [Nat.cast_zero]
  -- The superposition first lands in C(torus).
  let g b (z : A × Modes ι E m) t := f b (z.1, z.2.eval t)
  refine ⟨fun b z => modeOfL (toContinuousMap (g b z)), fun b a h u => ?_⟩
  rw [Nat.cast_zero, add_zero] at h
  have hc : Continuous (g b (a, u)) :=
    continuous_iff_continuousAt.2 fun _ =>
      (h _).contDiffAt.continuousAt.comp
        (f := fun t => (a, u.eval t))
        (continuousAt_const.prodMk (u.continuous_eval hr).continuousAt)
  refine ⟨?_, hc, (coef_modeOfL _).trans (congrArg hartleyCoefficient (funext (toContinuousMap_eval hc)))⟩
  refine (Parametric.of_contDiff (modeOfL (ι := ι) (E := F)).contDiff).comp
    (Parametric.curry_toContinuousMap (f := g) fun t => ?_)
  exact ((h (u.eval t)).reparam (φ := Prod.fst)
    (Eventually.of_forall fun _ => continuousAt_fst)).comp
      (pc_eval hr (b, t) (a, u))

/-- One Fourier step: if the derivative of the nonlinearity is represented in order `s`,
    we can represent the spatial derivative of the output in order `s`. -/
private lemma coef_derivative
    {r t s : ℝ} (ht : (Fintype.card ι : ℝ) / 2 < t) (hr : t + 1 ≤ r)
    (hs : 0 ≤ s) (hst : s ≤ t) {y : E → F} {dy : E → E →L[ℝ] F}
    (hy : ∀ x, HasFDerivAt y (dy x) x)
    (u : Modes ι E r)
    (hc : Continuous (fun x => y (u.eval x)))
    (hc' : Continuous (fun x => dy (u.eval x)))
    (w : Modes ι (E →L[ℝ] F) s)
    (hw : w.coef = hartleyCoefficient (fun x => dy (u.eval x)))
    (i : ι) (n : ι → ℤ) :
    (Modes.bilin (ContinuousLinearMap.apply ℝ F) ht hs hst (Modes.derivative hr i u) w).coef n =
      -(2 * Real.pi * (n i : ℝ)) • hartleyCoefficient (fun x => y (u.eval x)) (-n) := by
  classical
  let v := Modes.derivative hr i u
  rw [Modes.coef_bilin _ _ _ _ (v.continuous_eval ht) hc' (v.hartleyCoefficient_eval ht).symm hw]
  simp_rw [ContinuousLinearMap.apply_apply]
  refine hartleyCoefficient_partial i hc (hc'.clm_apply (v.continuous_eval ht)) ?_ n
  intro x
  exact (hy (u.eval x)).comp_hasDerivAt_of_eq 0
    (u.hasDerivAt_eval hr ht x i) (by simp)

private theorem successor (ih : Step ι E F B A k m j)
    (ih' : Step ι E (E →L[ℝ] F) B A k m j) :
    Step ι E F B A k m (j + 1) := by
  intro hm hj f
  -- The vertical derivative.
  let D : (A × E →L[ℝ] F) →L[ℝ] (E →L[ℝ] F) :=
    (ContinuousLinearMap.inr ℝ A E).precomp F
  let df b z := D (fderiv ℝ (f b) z)
  -- Apply induction to both f and its derivative.
  have jm : j ≤ m := (Nat.le_succ _).trans hj
  obtain ⟨v, hv⟩ := ih hm jm f
  obtain ⟨w, hw⟩ := ih' hm jm df
  -- Combine by product and graph norm.
  have ht : (Fintype.card ι : ℝ) / 2 < m - 1 := lt_sub_iff_add_lt.mpr hm
  have hr : (m : ℝ) - 1 + 1 ≤ m := by simp
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hjt : (j : ℝ) ≤ m - 1 := le_sub_iff_add_le.mpr (by exact_mod_cast hj)
  have hj1 : ((j + 1 : ℕ) : ℝ) ≤ j + 1 := by simp
  let Bop := Modes.bilin (E := E) (ContinuousLinearMap.apply ℝ F) ht hj0 hjt
  let bdy b (z : A × Modes ι E m) i := Bop (Modes.derivative hr i z.2) (w b z)
  let L := Modes.ungraph (ι := ι) (E := F) hj1
  refine ⟨fun b z => L (v b z, bdy b z), ?_⟩
  intro b a hf u
  simp only [Nat.cast_add, Nat.cast_one, ← add_assoc] at hf
  have hd (x : E) : HasFDerivAt (fun x => f b (a, x)) (df b (a, x)) x := by
    have hc := (hf x).contDiffAt
    have hy := (hc.differentiableAt (by simp)).hasFDerivAt
    exact hy.comp x ((hasFDerivAt_const a x).prodMk (hasFDerivAt_id x))
  obtain ⟨pv, cv, ev⟩ := hv b a (fun x => (hf x).mono (by simp)) u
  obtain ⟨pw, cw, ew⟩ := hw b a
    (fun x => (Parametric.of_contDiff D.contDiff).comp ((hf x).fderiv le_rfl)) u
  refine ⟨?_, cv, ?_⟩
  · refine (Parametric.of_contDiff L.contDiff).comp
      (pv.prodMk (Parametric.pi (g := bdy) fun i => ?_))
    have pc := (Parametric.of_contDiff Bop.isBoundedBilinearMap.contDiff).comp
      ((Parametric.of_contDiff ((Modes.derivative (E := E) hr i).contDiff.comp contDiff_snd)).prodMk pw)
    exact pc
  · refine (Modes.coef_ungraph hj1 _ _ ?_).trans ev
    intro i n
    rw [ev]
    exact coef_derivative ht hr hj0 hjt (dy := fun x => df b (a, x)) hd
      u cv cw _ ew i n

-- First for output universe at least the input universe so the
-- induction can change codomain from F to E →L F.
private theorem step_big {G : Type (max ue uf)}
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G] :
    Step ι E G B A k m j := by
  induction j generalizing G with
  | zero => exact zero
  | succ j ih => exact successor ih ih

private theorem step : Step ι E F B A k m j := by
  induction j with
  | zero => exact zero
  | succ j ih => exact successor ih step_big

private lemma cutoff (n : ℕ∞) {e : E} {t : Set E} (ht : t ∈ 𝓝 e) :
    ∃ φ : E → E, ContDiff ℝ n φ ∧ (∀ x, φ x ∈ t) ∧ ∀ᶠ x in 𝓝 e, φ x = x := by
  obtain ⟨r, hr, sub⟩ := Metric.mem_nhds_iff.mp ht
  let f : ContDiffBump e := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  refine ⟨fun x => f x • x + (1 - f x) • e,
    (f.contDiff.smul contDiff_id).add
      ((contDiff_const.sub f.contDiff).smul contDiff_const), ?_, ?_⟩
  · intro x
    apply sub
    have he : e ∈ Metric.ball e r := Metric.mem_ball_self hr
    by_cases hx : x ∈ Metric.ball e r
    · exact convex_ball e r hx he f.nonneg (sub_nonneg.mpr f.le_one) (by ring)
    · simp only [f.zero_of_le_dist (not_lt.mp hx), zero_smul, sub_zero,
        one_smul, zero_add]
      exact he
  · filter_upwards [f.eventuallyEq_one] with x hx
    simp [hx]

private theorem extend (hm : (Fintype.card ι : ℝ) / 2 + 1 < m)
    {b : B} {a : A} {e : E} {f : B → A × E → F}
    (hf : Parametric (k + m) f b (a, e)) :
    ∃ g : B → A × Modes ι E m → Modes ι F m,
      (∀ u, Parametric k g b (a, u)) ∧
      ∀ᶠ z in 𝓝 (b, a, e), ∀ u : Modes ι E m, ∀ t, u.eval t = z.2.2 →
        (g z.1 (z.2.1, u)).eval t = f z.1 z.2 := by
  have tend : ContinuousAt (fun z => (z.1.1, z.1.2, z.2)) ((b, a), e) :=
    continuousAt_fst.fst.prodMk (continuousAt_fst.snd.prodMk continuousAt_snd)
  obtain ⟨s, t, hs, has, ht, het, sub⟩ :=
    mem_nhds_prod_iff'.mp (tend.eventually hf.eventually)
  obtain ⟨φ, hφ, hφt, hφe⟩ := cutoff (k + m) (ht.mem_nhds het)
  let f' b (z : A × E) := f b (z.1, φ z.2)
  have hf' b a (h : (b, a) ∈ s) (x : E) : Parametric (k + m) f' b (a, x) :=
    Parametric.comp (sub (a := ((b, a), φ x)) ⟨h, hφt x⟩)
      (Parametric.of_contDiff (contDiff_fst.prodMk (hφ.comp contDiff_snd)))
  obtain ⟨g, hg⟩ := step (k := k) hm le_rfl f'
  refine ⟨g, fun u => (hg b a (hf' _ _ has) u).1, ?_⟩
  have hr : (Fintype.card ι : ℝ) / 2 < m := by linarith
  filter_upwards [(continuousAt_fst.prodMk continuousAt_snd.fst) (hs.mem_nhds has),
    continuousAt_snd.snd.eventually hφe] with z hz he
  intro u x hx
  obtain ⟨-, hc, hcf⟩ := hg z.1 z.2.1 (hf' _ _ hz) u
  rw [Modes.eval_eq hr hc hcf]
  simp [f', hx, he]

end Superposition

open Space

variable {P : Type*} [TopologicalSpace P] [Space P]

variable (ι) in
/-- A pointwise superposition lemma.

If `ψ` has a C^{k+m} fit at `(p,e)`, then it lifts to an operator on `H^m`
maps having C^k fits at `(p,u)` for all `u`. The lift realizes pointwise
composition near `(p,e)` for **all** maps, where their values lie in the
appropriate germ. -/
public theorem superpose_local {ψ : P × E → F} {s : Set (P × E)} {p : P} {e : E}
    (hm : (Fintype.card ι : ℝ) / 2 + 1 < m)
    (h : Fits (k + m) ψ s (p, e)) :
    ∃ G : P × Modes ι E m → Modes ι F m, (∀ u, Fits k G univ (p, u)) ∧
      ∀ᶠ z in 𝓝[s] (p, e), ∀ u : Modes ι E m, ∀ t,
        u.eval t = z.2 → (G (z.1, u)).eval t = ψ z := by
  obtain ⟨f, hf, heq⟩ := h.chart (k + m) (by simp)
  change parameters P × E → ambient P × E → F at f
  rw [Nat.cast_add] at hf
  have pc : Parametric (k + m) (fun b => f (b, 0)) (parameter p) (embedding p p, e) :=
    Parametric.reparam (φ := fun b => (b, 0)) hf
      (Eventually.of_forall fun _ => continuousAt_id.prodMk continuousAt_const)
  obtain ⟨g, hg, heval⟩ := Superposition.extend hm pc
  refine ⟨fun z => g (parameter z.1) (embedding p z.1, z.2), ?_, ?_⟩
  · intro u
    constructor
    · have t : ContinuousAt (fun z => (parameter z.1, embedding p z.1, z.2)) (p, u) :=
        (continuous_parameter.continuousAt.comp continuousAt_fst).prodMk
          (continuousAt_embedding (p, u))
      exact (hg u).continuousAt.tendsto.comp t.continuousWithinAt
    · exact ⟨fun _ => (0 : Modes ι F m), Eventually.of_forall fun _ => continuousAt_const,
        Eventually.of_forall fun _ => rfl⟩
    · intro n hn
      exact ⟨fun z => g z.1,
        Parametric.reparam (φ := Prod.fst) ((hg u).mono hn) (Eventually.of_forall fun _ => continuousAt_fst),
        Eventually.of_forall fun _ => rfl⟩
  · have t : ContinuousAt (fun z => (parameter z.1, embedding p z.1, z.2)) (p, e) :=
      (continuous_parameter.continuousAt.comp continuousAt_fst).prodMk
        (continuousAt_embedding (p, e))
    filter_upwards [mem_nhdsWithin_of_mem_nhds (t.eventually heval), heq] with z hz he
    exact fun u t ht => (hz u t ht).trans he

end Yamabe.Sobolev

end

end OAI
