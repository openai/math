module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Successive minima

The same definitions are used for real lattices, for height costs
over number fields, and for their variants with integrality conditions.
In all cases it will suffice that the admissible set spans and that the
possible costs are discrete.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

open Module (Basis finrank)
open scoped Classical

variable (K : Type*) [Field K] {V : Type*} [AddCommGroup V] [Module K V]

/-- Span of the points from `S` of cost at most `t`. -/
def lowSpan (S : Set V) (h : V → ℝ) (t : ℝ) : Submodule K V :=
  Submodule.span K {x ∈ S | h x ≤ t}

/-- Successive minimum (starting at index zero). -/
def minimum (S : Set V) (h : V → ℝ) (i : ℕ) : ℝ :=
  sInf {t | i < finrank K (lowSpan K S h t)}

/-- A hypothesis for attainment. -/
structure DiscreteCost (S : Set V) (h : V → ℝ) : Prop where
  span : Submodule.span K S = ⊤
  finite (t : ℝ) : (h '' {x ∈ S | h x ≤ t}).Finite

end OAI.NumberTheory.Transcendence.Arith
