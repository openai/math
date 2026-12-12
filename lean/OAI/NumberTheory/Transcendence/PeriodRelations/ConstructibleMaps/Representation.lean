module

public import OAI.NumberTheory.Transcendence.PeriodRelations.ConstructibleMaps.Algebra
public import OAI.NumberTheory.Transcendence.PeriodRelations.AlgebraicNumbers.Basic

/-! # Polytime constructible views

See also overview in Rel.

`View x` asks for a representation of x as f(p), with

* p an explicit finite tuple of algebraic numbers,
* **static arity** n and **static program** f,
* program f is Stable (a constructibility condition).

In particular, this mechanism stays in bounded algebraic complexity (ignoring
coefficients) even for objects specified extensionally (e.g. subsets of a GL,
not presented as equations) and even higher-order functions of such objects.

Think of this as having x available in polytime for symbolic use:
taking projections, passing to other groups, sampling, computing equations…

This is useful for internal results (and is not intended as an external codec).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.ConstructibleMaps

open Polytime

abbrev viewShape := sₚ ⊗ₚ sₚ ⊗ₚ wₚ

def View {α : Type} [Rel α] (x : α) : PTask viewShape :=
  SOMEP (n : ℕ) (f : (Fin n → ℂ) → α) (p : Fin n → ℂ),
    Ensure (Stable f ∧ f p = x) (Static n ∧ₚ Static f ∧ₚ Get p)

end OAI.NumberTheory.Transcendence.PeriodRelations.ConstructibleMaps
