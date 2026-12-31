module

public import OAI.NumberTheory.Langlands.Groupoid
public import OAI.NumberTheory.Langlands.LatticeModifications.Stack

/-!
# The physical library

Given registers for giant labels in a tensor category, the stack
construction gives a coherent library of physical registers.
Coherence in `LibraryValid`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Lab
open scoped Ac SG

/-- Representation of giant labels in a tensor category. -/
abbrev KitRep (K : LabelKit) (N : Ac) [Tensor N] := SGFun K.groupoid N.core

namespace KitRep

variable {K : LabelKit} {N : Ac.{0}} [Tensor N] (R : KitRep K N)
  {α : Type} (f : α → Lab K)

abbrev wire (A : Lab K) : N := R A

abbrev gate {A B : Lab K} (g : Gate A B) : IsoA (R.wire A) (R.wire B) := R.map g

abbrev stackObj (A : Finset α) : N := R (stack f A)

def stackUnit : IsoA (tUnit N) (R.stackObj f ∅) :=
  R.unit ≫₉ R.map (stack.unit f)

def stackOne (i : α) : IsoA (R.stackObj f {i}) (R.wire (f i)) :=
  R.map (stack.single f i)

variable [DecidableEq α] {A B C : Finset α}

def stackMul (h : CatWords A B C) :
    IsoA (R.stackObj f A ⊗ₒ R.stackObj f B) (R.stackObj f C) :=
  R.mul (stack f A) (stack f B) ≫₉ R.map (stack.merge f h)

open Classical in
def lib : Book N α where
  v := R.stackObj f
  unit := (R.stackUnit f).hom
  mul A B C := if h : CatWords A B C then (R.stackMul f h).hom else 0

theorem lib_mul (h : CatWords A B C) :
    (R.lib f).mul A B C = (R.stackMul f h).hom :=
  dite_eq_left h

theorem lib_mul_isIso (h : CatWords A B C) : ((R.lib f).mul A B C).IsIso := by
  rw [lib_mul _ _ h]
  exact IsoA.hom_isIso _

end KitRep
end OAI.NumberTheory.Langlands.LatticeModifications
