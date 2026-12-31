module

public import OAI.CategoryTheory.Langlands.Canopy
public import OAI.NumberTheory.Langlands.Tensor.BasicAdelic

/-!
# Comparison on products of tripods: basic formulation
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Tensor

open CategoryTheory.Langlands

/-- Comparison on products of tripods (before field extension). -/
def CanopyBasic : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (ι : Type), BasicAdelic (Canopy E ι (Fin 3)) .finite

end OAI.NumberTheory.Langlands.Tensor
