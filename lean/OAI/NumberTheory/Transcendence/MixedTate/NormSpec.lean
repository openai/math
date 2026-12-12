module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.Realizes
public import OAI.NumberTheory.Transcendence.Shared.TatePeriod

/-! Specification for paper 2 `cor:normalized`. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate

open Groups AlgebraicGeometry

/-- Normalize homology periods of all abelian varieties over qbar. -/
def normalizedField (ρ : ℂ) : IntermediateField qbar ℂ :=
  IntermediateField.adjoin qbar
    {z | ∃ (A : AGp (Sp qbar)) (n : FI) (X : HSys n),
      A.Realizes X ∧ ∃ i j, X.P i j / ρ = z}

def NormalizedTheorem : Prop :=
  ∀ ρ : ℂ, ρ^2 = tatePeriod → Transcendental (normalizedField ρ) tatePeriod

end OAI.NumberTheory.Transcendence.MixedTate
