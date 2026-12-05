module
public import OAI.Yamabe.NormedInstances.Basic
public import OAI.Yamabe.Manifolds.Bundle.Connection
public import OAI.Yamabe.Manifolds.Boundary
import OAI.Yamabe.Manifolds.Bundle.CovariantDerivative
import OAI.Yamabe.Manifolds.SmoothPaths
import OAI.Yamabe.Manifolds.BundleTangentFrame
import Mathlib.Analysis.ODE.ExistUnique

namespace OAI

/-!
# Parallel determination

A parallel section on a connected half-manifold is determined by its value anywhere.
-/

public section

open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

namespace Yamabe.Manifolds
open Filter Set Topology

variable {X E : Type*} [TopologicalSpace X] [Space X] [Model X E]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [RegularModel X 1] [HasBoundaryCharts X 1] [PreconnectedSpace X]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  {P : VectorBundle X V} {A : VectorConnection X V} {v w : X → V}

private theorem ode_zero_iff
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {t : ℝ} {A : ℝ → (V →L[ℝ] V)} (hA : ContinuousAt A t)
    {f : ℝ → V} (hf : ∀ᶠ s in 𝓝 t, HasDerivAt f (A s (f s)) s) :
    ∀ᶠ s in 𝓝 t, f s = 0 ↔ f t = 0 := by
  by_cases ht : f t = 0
  · simp only [ht, iff_true]
    change f =ᶠ[𝓝 t] fun _ => 0
    obtain ⟨K, hK⟩ := exists_gt ‖A t‖₊
    apply ODE_solution_unique_of_eventually (v := fun s => A s) (K := K) (s := fun _ => univ)
    · filter_upwards [hA.nnnorm.eventually (gt_mem_nhds hK)] with s hs
      exact ((A s).lipschitzWith.weaken hs.le).lipschitzOnWith
    · simpa using hf
    · filter_upwards with s
      simp [hasDerivAt_const]
    · exact ht
  · simp only [ht, iff_false]
    exact hf.self_of_nhds.continuousAt.eventually_ne ht

/-- Parallel section vanishing in the fiber, along ℝ. -/
private theorem zero_on_line {P : VectorBundle ℝ V} {A : VectorConnection ℝ V} {v : ℝ → V}
    (hP : P.Regular 1) (hA : P.SmoothConnection 0 A)
    (hv : P.SmoothSection 1 v) (h : P.covariantDerivative A v = 0) :
    v 0 = 0 ↔ v 1 = 0 := by
  refine PreconnectedSpace.induction₂' (fun t s => v t = 0 ↔ v s = 0) ?_
    ⟨fun _ _ _ => Iff.trans⟩ _ _
  intro t
  let f (s : ℝ) := (P.frame t s).symm (v s)
  let B := P.potential (P.frame t) A
  have hf : SmoothAt 1 f t := hv t
  have hB : SmoothAt 0 B t := by
    -- tangentBundle ℝ trivial
    have hBt : ((tangentBundle ℝ).hom 1).SmoothSectionAt 0 B t := hA t
    rw [tangentBundle_self] at hBt
    exact hBt
  have ha : ContinuousAt (fun s => -(B s 1)) t :=
    (hB.continuousAt.clm_apply continuousAt_const).neg
  have hd : ∀ᶠ s in 𝓝 t, HasDerivAt f ((-(B s 1)) (f s)) s := by
    filter_upwards [hf.eventually, (hP t).eventually_frame] with s hs hfr
    have eq : (1 : VectorBundle ℝ V).covariantDerivative B f s = 0 := by
      refine (Bundle.covariantDerivativeWithin_potentialWithin (A := A) (mem_univ s) uniqueDiffOnLeaves_univ (hP s).self hfr (hv s)).trans ?_
      rw [show P.covariantDerivativeWithin A v univ s = 0 from congrFun h s]
      simp
    rw [Bundle.covariantDerivative, Bundle.one_covariantDerivativeWithin] at eq
    have eq' := DFunLike.congr_fun eq 1
    simp only [diffWithin_selfModel, fderivWithin_univ, add_apply,
      ContinuousLinearMap.flip_apply, zero_apply] at eq'
    rw [neg_apply, ← eq_neg_of_add_eq_zero_left eq']
    exact (hs.contDiffAt.differentiableAt (by simp)).hasFDerivAt.hasDerivAt
  filter_upwards [ode_zero_iff ha hd] with s hs
  have hm (r : ℝ) : f r = 0 ↔ v r = 0 := by simp [f]
  have hz := (hm s).symm.trans (hs.trans (hm t))
  exact ⟨hz.symm, hz⟩

/-- A parallel section vanishing at a point vanishes identically. -/
theorem Bundle.Regular.parallel_zero (hP : P.Regular 1) (hA : P.SmoothConnection 0 A)
    (hv : P.SmoothSection 1 v) (h : P.covariantDerivative A v = 0) {x : X} (hx : v x = 0) :
    v = 0 := by
  funext y
  obtain ⟨γ, hγ, h0, h1⟩ := exists_smooth_path 1 x y
  have hvan : (P.pull γ).covariantDerivative (Connection.pull γ A) (v ∘ γ) = 0 := by
    rw [Bundle.covariantDerivative_pull hγ hv, h]
    funext t
    simp [Connection.pull, Connection.pullWithin]
  have : RegularModel X (0+1) := (inferInstance : RegularModel X 1)
  have hA' : (P.pull γ).SmoothConnection 0 (Connection.pull γ A) := hA.pull hγ hP
  have := zero_on_line (hP.pull hγ) hA' (hv.pull hγ) hvan
  simpa [h0, h1, hx] using this

/-- The connection derivative together with a value determines the section. -/
theorem Bundle.Regular.ext_covariantDerivative (hP : P.Regular 1) (hA : P.SmoothConnection 0 A)
    (hv : P.SmoothSection 1 v) (hw : P.SmoothSection 1 w)
    (h : P.covariantDerivative A v = P.covariantDerivative A w) {x : X} (hx : v x = w x) :
    v = w := by
  apply sub_eq_zero.mp
  refine hP.parallel_zero hA (hv.sub hw) ?_ (x := x) (by simp [hx])
  funext y
  exact (Bundle.covariantDerivativeWithin_sub (mem_univ y) uniqueDiffOnLeaves_univ (hv _) (hw _)).trans
    (sub_eq_zero.mpr (congrFun h y))

end Yamabe.Manifolds

end

end OAI
