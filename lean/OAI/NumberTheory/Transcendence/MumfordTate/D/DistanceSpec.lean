module

public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.Defs
public import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Defs
public import Mathlib.ModelTheory.Algebra.Ring.Basic
public import Mathlib.ModelTheory.Order

/-!
# Semialgebraic separation (P1)
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.D

open Arith FirstOrder

/-- First-order language of ordered rings. -/
abbrev orderedRing := Language.ring.sum Language.order

/-- Canonical ordered-ring structure on ℝ. -/
abbrev realStructure : orderedRing.Structure ℝ :=
  letI := Language.orderStructure ℝ
  letI := FirstOrder.Ring.compatibleRingOfRing ℝ
  inferInstance

attribute [local instance] realStructure

/-- The parameters `a` are algebraic of degree ≤ e and logarithmic height ≤ B. -/
def ParamBound {κ : Type} (e : ℕ) (B : ℝ) (a : κ → ℝ) : Prop :=
  ∀ j, IsAlgebraic ℚ (a j) ∧ (minpoly ℚ (a j)).natDegree ≤ e ∧ height (a j) ≤ B

/-- `cor:D-distance`. In `distance`, we give the bound pointwise, even for the
sup norm (so in particular for Euclidean distance). -/
structure DistanceResults (P : IntermediateField qbar ℂ) : Prop where
  boundary (ι κ : Type) [Finite ι] [Finite κ]
      (x : ι → ℝ) (hx : ∀ i, IsAlgebraic P (x i : ℂ))
      (e : ℕ) (φ : orderedRing.Formula (Unit ⊕ ι ⊕ κ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, 1 ≤ B → ∀ a : κ → ℝ, ParamBound e B a →
      ∀ t ∈ frontier {u | φ.Realize (Sum.elim (fun _ ↦ u) (Sum.elim x a))},
        t ≠ 0 → Real.exp (-C * B) ≤ |t| ∧ |t| ≤ Real.exp (C * B)
  distance (ι κ : Type) [Fintype ι] [Finite κ]
      (x : ι → ℝ) (hx : ∀ i, IsAlgebraic P (x i : ℂ))
      (e : ℕ) (φ : orderedRing.Formula (ι ⊕ ι ⊕ κ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, 1 ≤ B → ∀ a : κ → ℝ, ParamBound e B a →
      let s := {y | φ.Realize (Sum.elim y (Sum.elim x a))}
      IsClosed s → x ∉ s → ∀ y ∈ s, Real.exp (-C * B) ≤ dist x y

def KZDistance : Prop := DistanceResults KZ.periodField

end OAI.NumberTheory.Transcendence.MumfordTate.D
