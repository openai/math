module

public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings

/-! Set of complex conjugations for a finite Galois number field. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands

open NumberField

variable (K : Type) [Field K] [NumberField K]

/-- The set of complex conjugations. -/
def conjugations : Set Gal(K/ℚ) :=
  {c | ∃ φ : K →+* ℂ, ComplexEmbedding.IsConj φ c}

end OAI.NumberTheory.Langlands
