module

public import OAI.Yamabe.Manifolds.Bundle.Connection
import OAI.Yamabe.Manifolds.FormSlice
import OAI.Yamabe.Manifolds.ProductModel
import OAI.Yamabe.Manifolds.Space.Basic
import OAI.Yamabe.Manifolds.BundleParametricSections

namespace OAI

/-!
Restriction to slices in the case where the base is a product of a
topological parameter space with a manifold. Connection operations
are leafwise by construction; no regularity hypotheses needed.
-/

public section

namespace Yamabe.Manifolds
open scoped Yamabe.NormedInstances

set_option maxSynthPendingDepth 8

variable {X : Type*} [TopologicalSpace X] [Space X]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Model X E]
  {T : Type*} [TopologicalSpace T]
  {G : Type*} [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

namespace Bundle

section Principal
variable (P Q : Bundle (Param T × X) G) (u : (Param T × X) → G) (A : Connection (Param T × X) G) (s : Set (Param T × X))
  (t : Param T) (x : X)

open scoped LieCharts in
theorem gaugeWithin_slice :
    P.gaugeWithin Q u A s (t,x) =
      (P.pull (Prod.mk t)).gaugeWithin (Q.pull (Prod.mk t))
        (u ∘ Prod.mk t) (A ∘ Prod.mk t) (Prod.mk t ⁻¹' s) x := by
  unfold gaugeWithin Lie.logDerivativeWithin
  rw [diffWithin_param]
  rfl

theorem gauge_slice :
    P.gauge Q u A (t,x) =
      (P.pull (Prod.mk t)).gauge (Q.pull (Prod.mk t))
        (u ∘ Prod.mk t) (A ∘ Prod.mk t) x :=
  gaugeWithin_slice P Q u A Set.univ t x

theorem potentialWithin_slice :
    P.potentialWithin u A s (t,x) =
      (P.pull (Prod.mk t)).potentialWithin (u ∘ Prod.mk t) (A ∘ Prod.mk t)
        (Prod.mk t ⁻¹' s) x :=
  gaugeWithin_slice P 1 u⁻¹ A s t x

theorem potential_slice :
    P.potential u A (t,x) =
      (P.pull (Prod.mk t)).potential (u ∘ Prod.mk t) (A ∘ Prod.mk t) x :=
  potentialWithin_slice P u A Set.univ t x

theorem curvatureWithin_slice :
    P.curvatureWithin A s (t,x) =
      (P.pull (Prod.mk t)).curvatureWithin (A ∘ Prod.mk t) (Prod.mk t ⁻¹' s) x := by
  simp only [curvatureWithin, exteriorDerivativeWithin_param, Function.comp_def, potentialWithin_slice]
  rfl

theorem curvature_slice :
    P.curvature A (t,x) =
      (P.pull (Prod.mk t)).curvature (A ∘ Prod.mk t) x :=
  curvatureWithin_slice P A Set.univ t x

variable {P A s t x} {n : ℕ∞}

theorem smoothConnectionWithin_slice_iff :
    (P.pull (Prod.mk t)).SmoothConnectionWithin n (A ∘ Prod.mk t) (Prod.mk t ⁻¹' s) x ↔
    SmoothWithin n ((fun y : (Param T × X) =>
      (((tangentBundle (Param T × X)).hom (1 : VectorBundle (Param T × X) (Lie G))).frame (t,x) y).symm
        (P.potentialWithin (P.frame (t,x)) A s y)) ∘ Prod.mk t) (Prod.mk t ⁻¹' s) x := by
  simp only [tangentBundle_param, Function.comp_def, potentialWithin_slice]
  rfl

theorem SmoothConnectionWithin.slice (h : P.SmoothConnectionWithin n A s (t,x)) :
    (P.pull (Prod.mk t)).SmoothConnectionWithin n (A ∘ Prod.mk t) (Prod.mk t ⁻¹' s) x := by
  rw [smoothConnectionWithin_slice_iff]
  exact SmoothWithin.comp h (smoothWithin_const.prodMk smoothWithin_id) (fun _ h => h)

theorem SmoothConnectionAt.slice (h : P.SmoothConnectionAt n A (t,x)) :
    (P.pull (Prod.mk t)).SmoothConnectionAt n (A ∘ Prod.mk t) x :=
  SmoothConnectionWithin.slice (s := Set.univ) h

theorem SmoothConnectionOn.slice (h : P.SmoothConnectionOn n A s) (t : Param T) :
    (P.pull (Prod.mk t)).SmoothConnectionOn n (A ∘ Prod.mk t) (Prod.mk t ⁻¹' s) :=
  fun x hx => (h (t,x) hx).slice

theorem SmoothConnection.slice (h : P.SmoothConnection n A) (t : Param T) :
    (P.pull (Prod.mk t)).SmoothConnection n (A ∘ Prod.mk t) :=
  fun x => (h (t,x)).slice

end Principal

section Vector
variable (P : VectorBundle (Param T × X) V) (Q : VectorBundle (Param T × X) W) (φ : (Param T × X) → V ≃L[ℝ] W)
  (A : VectorConnection (Param T × X) V) (v : (Param T × X) → V) (s : Set (Param T × X)) (t : Param T) (x : X)

theorem covariantDerivativeWithin_slice :
    P.covariantDerivativeWithin A v s (t,x) =
      (P.pull (Prod.mk t)).covariantDerivativeWithin (A ∘ Prod.mk t) (v ∘ Prod.mk t)
        (Prod.mk t ⁻¹' s) x := by
  unfold covariantDerivativeWithin
  rw [diffWithin_param]
  rfl

theorem covariantDerivative_slice :
    P.covariantDerivative A v (t,x) =
      (P.pull (Prod.mk t)).covariantDerivative (A ∘ Prod.mk t) (v ∘ Prod.mk t) x :=
  covariantDerivativeWithin_slice P A v Set.univ t x

theorem transportWithin_slice :
    P.transportWithin Q φ A s (t,x) =
      (P.pull (Prod.mk t)).transportWithin (Q.pull (Prod.mk t))
        (φ ∘ Prod.mk t) (A ∘ Prod.mk t) (Prod.mk t ⁻¹' s) x := by
  unfold transportWithin
  rw [covariantDerivativeWithin_slice]
  rfl

theorem transport_slice :
    P.transport Q φ A (t,x) =
      (P.pull (Prod.mk t)).transport (Q.pull (Prod.mk t))
        (φ ∘ Prod.mk t) (A ∘ Prod.mk t) x :=
  transportWithin_slice P Q φ A Set.univ t x

end Vector
end Bundle

namespace Connection

variable {Y : Type*} [TopologicalSpace Y] [Space Y]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [Model Y F]

theorem pullWithin_slice (f : (Param T × X) → Y) (s : Set (Param T × X)) (A : Y → F →L[ℝ] V)
    (t : Param T) (x : X) :
    pullWithin f s A (t,x) = pullWithin (f ∘ Prod.mk t) (Prod.mk t ⁻¹' s) A x := by
  unfold pullWithin
  rw [diffWithin_param]
  rfl

theorem pull_slice (f : (Param T × X) → Y) (A : Y → F →L[ℝ] V)
    (t : Param T) (x : X) :
    pull f A (t,x) = pull (f ∘ Prod.mk t) A x :=
  pullWithin_slice f Set.univ A t x

end Connection
end Yamabe.Manifolds

end

end OAI
