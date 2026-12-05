module

public import OAI.Yamabe.Manifolds.Parametric.HigherDerivatives
public import OAI.Yamabe.Manifolds.Currying
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import OAI.Yamabe.Manifolds.SmoothCurrying
import Mathlib.Analysis.Normed.Module.FiniteDimension

namespace OAI

/-!
# Currying a compact parameter of a Parametric family

A compact parameter can be curried, giving Parametric maps valued in continuous
functions. Conversely, when the spatial domain is finite-dimensional this
identifies Parametric families over `P × K` and C(K,F)-valued ones over `P`.

The finite dimension assumption for uncurrying comes from differentiating
in operator norm: continuity of the evaluation on `C(K,F)` would only give
strong operator continuity.
-/

open Set Filter
open scoped Topology

public section
namespace Yamabe.Manifolds

universe u v

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]

theorem eventually_all_compact {X : Type*} {l : Filter X} {r : X → K → Prop}
    (h : ∀ k, ∀ᶠ z in l ×ˢ 𝓝 k, r z.1 z.2) : ∀ᶠ x in l, ∀ k, r x k := by
  have : ∀ᶠ z in l ×ˢ 𝓝ˢ (univ : Set K), r z.1 z.2 := by
    rw [isCompact_univ.prod_nhdsSet_eq_biSup]
    simpa only [eventually_iSup, mem_univ, forall_const] using h
  exact this.curry.mono fun _ hx k => hx.self_of_nhdsSet k (mem_univ _)

variable {P : Type*} [TopologicalSpace P]
  {E : Type u} {F : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {p : P} {x : E} {n : ℕ∞}

private def reorderedParameters (f : P → E → K → F) (z : P × K) (x : E) := f z.1 x z.2

variable {f : P → E → K → F}

private theorem eventually_parametric (h : ∀ k, Parametric n (reorderedParameters f) (p, k) x) :
    ∀ᶠ y in 𝓝 (p, x), ∀ k, Parametric n (reorderedParameters f) (y.1, k) y.2 := by
  refine eventually_all_compact fun k => ?_
  rw [← nhds_prod_eq]
  have hp : ContinuousAt (fun z : (P × E) × K => ((z.1.1, z.2), z.1.2)) ((p, x), k) :=
    (continuousAt_fst.fst.prodMk continuousAt_snd).prodMk continuousAt_fst.snd
  exact hp.eventually (h k).eventually

omit [CompactSpace K] in
private theorem continuous_in_parameter
    (h : ∀ k, Parametric n (reorderedParameters f) (p, k) x) : Continuous (f p x) :=
  continuous_iff_continuousAt.mpr fun k =>
    (h k).continuousAt.comp (f := fun k => ((p,k),x))
      ((continuousAt_const.prodMk continuousAt_id).prodMk continuousAt_const)

private theorem continuousAt_curried (h : ∀ k, Parametric n (reorderedParameters f) (p, k) x) :
    ContinuousAt (fun y : P × E => toContinuousMap (f y.1 y.2)) (p, x) := by
  refine tendsto_toContinuousMap ((eventually_parametric h).mono fun _ hy => continuous_in_parameter hy) (continuous_in_parameter h) (fun k => ?_)
  rw [← nhds_prod_eq]
  exact (h k).continuousAt.comp (x := ((p,x),k)) (f := fun z : (P×E)×K => ((z.1.1, z.2), z.1.2))
    ((continuousAt_fst.fst.prodMk continuousAt_snd).prodMk continuousAt_fst.snd)

private noncomputable def spatialDerivative (f : P → E → K → F) (q : P) (y : E) (k : K) :=
  fderiv ℝ (reorderedParameters f (q,k)) y

omit [CompactSpace K] in
private theorem parametric_spatialDerivative
    (h : ∀ k, Parametric (n + 1) (reorderedParameters f) (p, k) x) (k : K) :
    Parametric n (reorderedParameters (spatialDerivative f)) (p, k) x := (h k).fderiv le_rfl

private theorem hasFDerivAt_curried (h : ∀ k, Parametric (n + 1) (reorderedParameters f) (p, k) x) :
    HasFDerivAt (fun y => toContinuousMap (f p y)) (curryOperator (toContinuousMap (spatialDerivative f p x))) x := by
  obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff.mp <|
    (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually (eventually_parametric h)
  dsimp at hr'
  apply HasFDerivWithinAt.hasFDerivAt _ (Metric.ball_mem_nhds x hr)
  refine hasFDerivWithinAt_curry (convex_ball ..) (Metric.mem_ball_self hr)
    (f' := fun y => toContinuousMap (spatialDerivative f p y)) ?_ ?_
  · intro k y hy
    rw [toContinuousMap_eval (continuous_in_parameter (parametric_spatialDerivative (hr' hy)))]
    exact (((hr' hy k).contDiffAt.differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt).congr
      (fun _ hz => toContinuousMap_eval (continuous_in_parameter (hr' hz)) _) (toContinuousMap_eval (continuous_in_parameter (hr' hy)) _)
  · exact ((continuousAt_curried (parametric_spatialDerivative h)).comp (f := fun y => (p, y))
      (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt

private theorem curry_zero (h : ∀ k, Parametric 0 (reorderedParameters f) (p, k) x) :
    Parametric 0 (fun q y => toContinuousMap (f q y)) p x :=
  Parametric.of_zero ((eventually_parametric h).mono fun _ hy => continuousAt_curried hy)

private theorem curry_succ (h : ∀ k, Parametric (n + 1) (reorderedParameters f) (p, k) x)
    (hd : Parametric n (fun q y => toContinuousMap (spatialDerivative f q y)) p x) :
    Parametric (n + 1) (fun q y => toContinuousMap (f q y)) p x := by
  have hh := (hd.post (ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := C(K,E →L[ℝ] F))
    (F := E →L[ℝ] C(K,F)) curryOperator))
  exact hh.of_succ ((eventually_parametric h).mono fun _ hy => ⟨hasFDerivAt_curried hy, continuousAt_curried hy⟩)

private theorem curry_aux {G : Type (max u v)} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : P → E → K → G} {m : ℕ} (h : ∀ k, Parametric m (reorderedParameters f) (p, k) x) :
    Parametric m (fun q y => toContinuousMap (f q y)) p x := by
  induction m generalizing G with
  | zero =>
    rw [Nat.cast_zero] at h ⊢
    exact curry_zero h
  | succ m ih =>
    rw [Nat.cast_succ] at h ⊢
    exact curry_succ h (ih (parametric_spatialDerivative h))

theorem Parametric.curry_toContinuousMap
    (h : ∀ k, Parametric n (fun z : P × K => fun y => f z.1 y z.2) (p, k) x) :
    Parametric n (fun q y => toContinuousMap (f q y)) p x := by
  apply Parametric.of_eventually_nat
  filter_upwards [eventually_parametric (f := f) h] with y hy m hm
  have h' := fun k => (hy k).mono hm
  cases m with
  | zero =>
    rw [Nat.cast_zero] at h' ⊢
    exact curry_zero h'
  | succ m =>
    rw [Nat.cast_succ] at h' ⊢
    exact curry_succ h' (curry_aux (parametric_spatialDerivative h'))

theorem Parametric.curry_C {f : P → E → C(K,F)}
    (h : ∀ k, Parametric n (fun z : P × K => fun y => f z.1 y z.2) (p, k) x) :
    Parametric n f p x := by
  simpa only [toContinuousMap_coe] using Parametric.curry_toContinuousMap (f := fun q y => f q y) h

variable [FiniteDimensional ℝ E]

theorem continuousAt_cmm_of_apply {m : ℕ} {A : P → E [×m]→L[ℝ] F}
    (h : ∀ v, ContinuousAt (fun q => A q v) p) :
    ContinuousAt A p := by
  induction m with
  | zero =>
    apply (continuousMultilinearCurryFin0 ℝ E F).toHomeomorph.isInducing.continuousAt_iff.mpr
    exact h _
  | succ m ih =>
    let L := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m+1) => E) F
    apply L.toHomeomorph.isInducing.continuousAt_iff.mpr
    change ContinuousAt (fun q => (L (A q) : E →L[ℝ] E [×m]→L[ℝ] F)) p
    refine continuousAt_clm_apply.mpr fun x => ih fun v => ?_
    exact h (Fin.cons x v)

theorem Parametric.eval_C {f : P → E → C(K,F)} (hf : Parametric n f p x)
    {k : P → K} (hk : ∀ᶠ q in 𝓝 p, ContinuousAt k q) :
    Parametric n (fun q y => f q y (k q)) p x := by
  let L q := ContinuousMap.evalCLM (M := F) ℝ (k q)
  change Parametric n (fun q => (L q) ∘ f q) p x
  filter_upwards [hf.eventually, continuousAt_fst.eventually hk] with y hy hky
  constructor
  · exact (L y.1).contDiff.contDiffAt.comp _ hy.contDiffAt
  · intro m hm
    refine continuousAt_cmm_of_apply fun v => ?_
    let B (z : P×E) := iteratedFDeriv ℝ m (f z.1) z.2 v
    have hB : ContinuousAt B y :=
      (hy.continuousAt_iteratedFDeriv hm).eval continuousAt_const
    refine (hB.eval (hky.comp continuousAt_fst)).congr ?_
    filter_upwards [hy.eventually] with z hz
    rw [(L z.1).iteratedFDeriv_comp_left hz.contDiffAt (by exact_mod_cast hm)]
    rfl

theorem Parametric.uncurry_C {f : P → E → C(K,F)} (hf : Parametric n f p x) (k : K) :
    Parametric n (fun z : P × K => fun y => f z.1 y z.2) (p, k) x :=
  (hf.reparam (q := (p, k)) (φ := Prod.fst) (Eventually.of_forall fun _ => continuousAt_fst))
    |>.eval_C (k := Prod.snd) (Eventually.of_forall fun _ => continuousAt_snd)

end Yamabe.Manifolds

end

end OAI
