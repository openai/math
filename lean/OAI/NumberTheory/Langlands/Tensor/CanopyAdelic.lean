module

public import OAI.CategoryTheory.Langlands.Canopy
public import OAI.NumberTheory.Langlands.Tensor.TensorAdelic

/-!
# Comparison on products of tripods: adelic formulation
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Tensor

open CategoryTheory.Langlands

/-- Comparison on products of tripods. -/
def CanopyAdelic : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (ι : Type), Adelic (Canopy E ι (Fin 3)) .finite ∅

end OAI.NumberTheory.Langlands.Tensor
