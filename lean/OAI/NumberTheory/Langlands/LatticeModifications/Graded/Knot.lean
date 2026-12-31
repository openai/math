module

public import OAI.NumberTheory.Langlands.LatticeModifications.Raw
public import OAI.NumberTheory.Langlands.ShapeBatch

/-! # Packet product: term component -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped Ac

variable {N : Ac.{0}} {G : Type}
variable [Tensor N] [AddCommGroup G] (R : Graded N G)

/-- Value of the product of two terms, from product of values. -/
def Graded.knot (x y : Atom N G) :
    Mor (x.val R ⊗ₒ y.val R) ((x.mul y).val R) :=
  (tInterchange _ _ _ _).hom ≫ₐ (x.aux ⊗ₒ y.aux) ◁ₐ R.mul rfl

end OAI.NumberTheory.Langlands.LatticeModifications
