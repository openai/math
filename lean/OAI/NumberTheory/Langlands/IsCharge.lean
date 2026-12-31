module

public import OAI.NumberTheory.Langlands.TriCat

/-!
# Charges
-/

public section

namespace OAI.NumberTheory.Langlands

variable {C : TriCat} {G : Type*} [AddCommGroup G]

/-- A charge on a triangle category. -/
@[expose] def IsCharge (W : C → G) : Prop :=
  ∀ ⦃A X B⦄, C.ext A X B → W X = W A + W B

end OAI.NumberTheory.Langlands
