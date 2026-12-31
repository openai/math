module

public import OAI.NumberTheory.Langlands.LMS.Defs

/-! # Replica descent in a metric system -/

@[expose] public section
namespace OAI.NumberTheory.Langlands

variable {C : Ac} [Tensor C] [Rows C]

def Row.Iso.padFlip (A B : Row C) : Row.Iso (A * B * B) (A * B * B) :=
  (mulAssoc _ _ _).trans (((refl A).mul (mulComm B B)).trans (mulAssoc _ _ _).symm)

/-- Exact replica descent for points. -/
def LMS.Pad (S : LMS C) (A B : Row C) : Prop :=
  ∀ x : S (A * B),
    S.act (.padFlip A B) (S.mul x 0) = S.mul x 0 → ∃ y, x = S.mul y 0

end OAI.NumberTheory.Langlands
