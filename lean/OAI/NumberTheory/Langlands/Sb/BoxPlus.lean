module

public import OAI.NumberTheory.Langlands.AdditiveTensorCategories
public import OAI.NumberTheory.Langlands.AbelSb

/-! Join of cylinders in a tensor product. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Sb

open scoped Ac

variable {C : Ac} [Abel C] [Tensor C] {X Y : C}

/-- Sum of two cylinders; dual to the tensor of subobjects. -/
def boxPlus (U : Sb X) (V : Sb Y) : Sb (X ⊗ₒ Y) :=
  (tRight Y).sub U ⊔ (tLeft X).sub V

end OAI.NumberTheory.Langlands.Sb
