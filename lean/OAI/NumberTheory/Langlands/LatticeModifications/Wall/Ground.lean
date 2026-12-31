module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.Perfect

/-!
# Ground data for a framed wall

Common parameters for one or more words in Paper 4.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

/-- We use a ground field algebraic over the prime field (as fits
the residue field of the tilt field used in arc tests). The finite
factor set need not come from a number field here. -/
structure Ground where
  p : ℕ
  [prime : Fact p.Prime]
  k : Type
  [fld : Field k]
  [char : CharP k p]
  [algClosed : IsAlgClosed k]
  periodic (x : k) : ∃ i : ℕ, 0 < i ∧ x ^ (p ^ i) = x
  n : ℕ
  npos : 0 < n
  E : Type
  [fintype : Fintype E]
  [decEq : DecidableEq E]
  σ : Equiv.Perm E

namespace Ground

attribute [instance] prime fld char algClosed fintype decEq

end Ground

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
