module

public import OAI.Yamabe.Elliptic.FirstOrderDef
public import OAI.Yamabe.Manifolds.LaplacianOperators
public import OAI.Yamabe.Manifolds.Riemannian.SmoothMetric
import Mathlib.Analysis.LocallyConvex.SeparatingDual

namespace OAI

/-!
A formal adjoint satisfies a pointwise Green identity involving the boundary flux.
-/

public section

noncomputable section

namespace Yamabe.Elliptic

open Yamabe.Manifolds
open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

variable {X E V W : Type}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The tangent vector field with pairing against covectors given by the symbol. -/
def flux (k : X → Gram W) (σ : X → (E →L[ℝ] ℝ) → V → W)
    (u : X → V) (v : X → W) (x : X) : E :=
  Classical.epsilon fun z => ∀ ξ : E →L[ℝ] ℝ, ξ z = k x (σ x ξ (u x)) (v x)

/-- To identify the flux it suffices to test against covectors. -/
theorem flux_eq {k : X → Gram W} {σ : X → (E →L[ℝ] ℝ) → V → W}
    {u : X → V} {v : X → W} {x : X} {z : E}
    (hz : ∀ ξ : E →L[ℝ] ℝ, ξ z = k x (σ x ξ (u x)) (v x)) :
    flux k σ u v x = z := by
  have he : ∃ y : E, ∀ ξ : E →L[ℝ] ℝ, ξ y = k x (σ x ξ (u x)) (v x) := ⟨z, hz⟩
  exact (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).mpr fun ξ =>
    (Classical.epsilon_spec he ξ).trans (hz ξ).symm

variable [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The negative transpose of the symbol, unconditionally defined. -/
def adjSym (h : X → Gram V) (k : X → Gram W)
    (σ : X → (E →L[ℝ] ℝ) → V → W) (x : X) (ξ : E →L[ℝ] ℝ) (b : W) : V :=
  Classical.epsilon fun a' => ∀ a, k x (σ x ξ a) b = -h x a a'

theorem adjSym_spec_of_exists {h : X → Gram V} {k : X → Gram W}
    {σ : X → (E →L[ℝ] ℝ) → V → W} {x : X} {ξ : E →L[ℝ] ℝ} {b : W}
    (he : ∃ a', ∀ a, k x (σ x ξ a) b = -h x a a') (a : V) :
    k x (σ x ξ a) b = -h x a (adjSym h k σ x ξ b) :=
  Classical.epsilon_spec he a

variable [TopologicalSpace X] [Space X] [Model X E]

/-- Formal adjoints for first-order operators on sections. -/
structure Adjoint (g : Riemannian X) (P : VectorBundle X V) (Q : VectorBundle X W)
    (h : X → Gram V) (k : X → Gram W)
    (D : (X → V) → X → W) (σ : X → (E →L[ℝ] ℝ) → V → W)
    (D' : (X → W) → X → V) (σ' : X → (E →L[ℝ] ℝ) → W → V) : Prop where
  hg : Riemannian.SmoothMetric ⊤ g
  hP : P.Regular ⊤
  hQ : Q.Regular ⊤
  hh : P.SmoothFiberMetric ⊤ h
  hk : Q.SmoothFiberMetric ⊤ k
  op : FirstOrder P Q D σ
  op' : FirstOrder Q P D' σ'
  green {x} {u} {v} : P.SmoothSectionAt 1 u x → Q.SmoothSectionAt 1 v x →
    k x (D u x) (v x) - h x (u x) (D' v x) = divergence g (flux k σ u v) x

/-- The formal adjoint operator, unconditionally defined. -/
def adjOp (g : Riemannian X) (P : VectorBundle X V) (h : X → Gram V) (k : X → Gram W)
    (D : (X → V) → X → W) (σ : X → (E →L[ℝ] ℝ) → V → W)
    (v : X → W) (x : X) : V :=
  Classical.epsilon fun a => ∀ u, P.SmoothSectionAt 1 u x →
    k x (D u x) (v x) - h x (u x) a = divergence g (flux k σ u v) x

theorem adjOp_spec_of_exists {g : Riemannian X} {P : VectorBundle X V}
    {h : X → Gram V} {k : X → Gram W} {D : (X → V) → X → W}
    {σ : X → (E →L[ℝ] ℝ) → V → W} {v : X → W} {x : X}
    (he : ∃ a, ∀ u, P.SmoothSectionAt 1 u x →
      k x (D u x) (v x) - h x (u x) a = divergence g (flux k σ u v) x)
    {u} (hu : P.SmoothSectionAt 1 u x) :
    k x (D u x) (v x) - h x (u x) (adjOp g P h k D σ v x) =
      divergence g (flux k σ u v) x :=
  Classical.epsilon_spec he u hu

end Yamabe.Elliptic

end

end

end OAI
