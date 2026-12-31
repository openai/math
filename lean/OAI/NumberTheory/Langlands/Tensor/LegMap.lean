module

public import OAI.NumberTheory.Langlands.Tensor.Restricts

/-!
# Array action of legwise maps
-/

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.Langlands.Tensor

variable {ι : Type} {α β : ι → Type} {K : Type} [CommSemiring K]

/-- Apply maps on all legs. -/
def legMap (M : ∀ i, Matrix (β i) (α i) K)
    (t : (∀ i, α i) → K) (b : ∀ i, β i) : K :=
  ∑ᶠ a, (∏ᶠ i, M i (b i) (a i)) * t a

end OAI.NumberTheory.Langlands.Tensor
