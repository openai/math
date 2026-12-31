module

public import Mathlib.LinearAlgebra.Charpoly.Basic
public import OAI.NumberTheory.Langlands.GaloisBasic
public import OAI.NumberTheory.Langlands.Jordan.Defs

/-!
# Matching spectra and Jordan data over the algebraic numbers

The definitions use embeddings into (usually algebraically closed) coefficient fields.
Rationality of data is tested by stability under varying the embedding. Equivalently for
spectra, this is descent of the associated monic polynomial.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

variable {k l : Type} [Field k] [Field l]
variable (ι : AlgClosure ℚ →+* k) (ι' : AlgClosure ℚ →+* l)
  (E : IntermediateField ℚ (AlgClosure ℚ))

/-- Same algebraic multiset, via the embeddings. -/
def SameRoots (s : Multiset k) (t : Multiset l) : Prop :=
  ∃ u : Multiset (AlgClosure ℚ), u.map ι = s ∧ u.map ι' = t

/-- Rationality of an algebraic multiset over `E`. -/
def RootsOver (s : Multiset k) : Prop :=
  ∀ j : AlgClosure ℚ →+* k, (∀ x ∈ E, j x = ι x) → SameRoots ι j s s

variable {V V' : Type} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  [AddCommGroup V'] [Module l V'] [FiniteDimensional l V']

/-- Same algebraic Jordan data, tested via nullities on all powers.
Used for operators whose characteristic polynomials split. -/
structure SameJordan (A : Module.End k V) (B : Module.End l V') : Prop where
  roots : SameRoots ι ι' A.charpoly.roots B.charpoly.roots
  nullity : ∀ x n, Jordan.nullity A (ι x) n = Jordan.nullity B (ι' x) n

/-- Rationality of algebraic Jordan data over `E`. -/
def JordanOver (A : Module.End k V) : Prop :=
  ∀ j : AlgClosure ℚ →+* k, (∀ x ∈ E, j x = ι x) → SameJordan ι j A A

end OAI.NumberTheory.Langlands
