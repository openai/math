module

public import OAI.NumberTheory.Langlands.ScoreRep

/-!
# Tight sequences of scores
-/

@[expose] public section

open Filter

namespace OAI.NumberTheory.Langlands

variable {I : Type*} {L : I → Type*} [∀ i, CompleteLattice (L i)] [∀ i, Ranked (L i)]

/-- Approximation by scores with uniformly bounded range,
in the L² distance rescaled by `Real.sqrt (c i)`. When total
rescaled masses are bounded, this is a form of uniform integrability. -/
def UFrame.STight (U : UFrame I) (c : I → ℝ) (f : ∀ i, Score2 (L i)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ᶠ i in U.f, ∃ g : Score2 (L i),
    g.InRange (-C) C ∧ Real.sqrt (c i) * (f i).d2 g < ε

end OAI.NumberTheory.Langlands
