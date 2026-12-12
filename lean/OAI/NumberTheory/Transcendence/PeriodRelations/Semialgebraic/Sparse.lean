module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Polytime.Computation
public import Mathlib.Algebra.Polynomial.Basic

/-!
# Sparse polynomial encodings

Internal representations for polynomial time. A key/value entry per member
of the support (with corresponding coefficient), in arbitrary order.
For MvPolynomial also covers sparse exponents. All exponents unary (nat).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodRelations.Semialgebraic
open Polytime

instance repFinsupp {α M : Type*} [Zero M] [PRep α] [PRep M] :
    PRep (α →₀ M) :=
  ⟨fun f => Get f.graph⟩

instance repAddMonoidAlgebra {R α : Type*} [Semiring R] [PRep R] [PRep α] :
    PRep (AddMonoidAlgebra R α) :=
  ⟨fun f => Get f.coeff⟩

instance repPolynomial {R : Type*} [Semiring R] [PRep R] :
    PRep (Polynomial R) :=
  ⟨fun f => Get f.toFinsupp⟩

end OAI.NumberTheory.Transcendence.PeriodRelations.Semialgebraic
