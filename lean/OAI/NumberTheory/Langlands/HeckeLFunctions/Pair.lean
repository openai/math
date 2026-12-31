module

public import Mathlib.Data.Fintype.Prod

/-!
# Pair of legs
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions

/-- Strictly increasing pair. -/
@[ext]
structure PairIdx (n : ℕ) where
  i : Fin n
  j : Fin n
  lt : i < j
deriving DecidableEq

namespace PairIdx

variable {n : ℕ}

/-- Identification with the upper triangle. -/
def equivSubtype : PairIdx n ≃ {p : Fin n × Fin n // p.1 < p.2} where
  toFun p := ⟨(p.i, p.j), p.lt⟩
  invFun p := ⟨p.val.1, p.val.2, p.property⟩

instance : Fintype (PairIdx n) :=
  Fintype.ofEquiv _ equivSubtype.symm

lemma ne (p : PairIdx n) : p.i ≠ p.j := Fin.ne_of_lt p.lt

instance : IsEmpty (PairIdx 1) := ⟨fun p => by have := p.lt; omega⟩

/-- The pair 0,1. -/
def two : PairIdx 2 := ⟨0, 1, by decide⟩

instance : Unique (PairIdx 2) where
  default := two
  uniq p := by
    have hp := p.lt
    exact PairIdx.ext (show p.i = 0 by omega) (show p.j = 1 by omega)

end PairIdx

end OAI.NumberTheory.Langlands.HeckeLFunctions
