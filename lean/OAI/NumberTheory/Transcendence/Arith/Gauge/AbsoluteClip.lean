module

public import OAI.NumberTheory.Transcendence.Basic
public import OAI.NumberTheory.Transcendence.Arith.Gauge.Absolute
public import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Absolute matrix clipping

We want a small-height representative modulo low rank.

* In `graph`, the input can be a linear *relation*, not necessarily a graph.
  The partial cost hypothesis here only uses average determinant cost.
  The output gives a low joint-height matrix `B` which, modulo low rank,
  agrees with a true linear section of the relation.
* In the corollary `columns`, given a matrix with individual bounds on
  column heights, we can arrange a joint bound modulo low rank.

No field of definition constraint.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Gauge

open Real
open Module (Basis finrank)
open scoped Classical TensorProduct

universe u v w

class AbsoluteClip : Prop where
  graph {I : Type u} {J : Type v} [Fintype I] [Fintype J]
      {V : Type w} [AddCommGroup V] [Module qbar V] [FiniteDimensional qbar V]
      (p : V →ₗ[qbar] (I → qbar)) (q : V →ₗ[qbar] (J → qbar))
      (hp : Function.Surjective p) (hinj : ∀ x, p x = 0 → q x = 0 → x = 0)
      {ε H : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) (hH : 0 ≤ H)
      (hcost : cost (fun v : Emb qbar => fun x => max (sup v (p x)) (sup v (q x))) ≤
        finrank qbar V * H) :
      ∃ A B : Matrix J I qbar,
        (∀ x, ∃ y, p y = x ∧ q y = A.mulVec x) ∧
        (B - A).rank ≤ ε * finrank qbar V ∧
        affineHeight (fun ij : J × I => B ij.1 ij.2) ≤
          100 * (H + log ((finrank qbar V : ℝ) + 1) + 1) / ε
  columns {I : Type u} {J : Type v} [Fintype I] [Fintype J]
      (A : Matrix J I qbar)
      {ε H : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) (hH : 0 ≤ H)
      (hcol : ∀ i, affineHeight (fun j => A j i) ≤ H) :
      ∃ B : Matrix J I qbar,
        (B - A).rank ≤ ε * Fintype.card I ∧
        affineHeight (fun ij : J × I => B ij.1 ij.2) ≤
          100 * (H + log ((Fintype.card I : ℝ) + 1) + 1) / ε

end OAI.NumberTheory.Transcendence.Arith.Gauge
