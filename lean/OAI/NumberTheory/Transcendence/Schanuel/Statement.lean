module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-! # Schanuel's conjecture (statement)

Manuscript on Schanuel, thm:SC. `Fin n` indexes the finite tuple,
`Complex.exp` is Mathlib's complex exponential, and
`IntermediateField.adjoin` forms the field generated over `ℚ`.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Schanuel

def Conjecture : Prop :=
  ∀ (n : ℕ) (z : Fin n → ℂ), LinearIndependent ℚ z →
    (n : Cardinal) ≤ Algebra.trdeg ℚ
      (IntermediateField.adjoin ℚ (Set.range z ∪ Set.range (Complex.exp ∘ z)))

end OAI.NumberTheory.Transcendence.Schanuel
