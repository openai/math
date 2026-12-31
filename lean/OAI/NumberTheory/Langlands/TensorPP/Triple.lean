module

public import OAI.NumberTheory.Langlands.TensorPP.TensorPP

/-! Two-position cylinders on triple products. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.TensorPP
open scoped Ac

variable {C : Ac} [Tensor C] {P : RawPP C} (T : TensorPP P)

/-- Predicate on positions 1 and 2 in a triple product. -/
def cyl12 {X Y : C} (Z : C) (p : P.pred (X ⊗ₒ Y)) : P.pred (X ⊗ₒ Y ⊗ₒ Z) :=
  P.map (tAssoc X Y Z).hom (T.cyl Z p)

/-- Predicate on positions 1 and 3 in a triple product. -/
def cyl13 {X Z : C} (Y : C) (p : P.pred (X ⊗ₒ Z)) : P.pred (X ⊗ₒ Y ⊗ₒ Z) :=
  P.map (X ◁ₐ (tBraid Z Y).hom) (T.cyl12 Y p)

end OAI.NumberTheory.Langlands.TensorPP
