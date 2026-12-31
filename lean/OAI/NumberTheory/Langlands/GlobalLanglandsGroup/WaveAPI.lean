module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Obstacle
public import OAI.NumberTheory.Langlands.Flath
public import OAI.NumberTheory.Langlands.AutRealization

/-!
# Scalar wave obstacle in positive rank

The interface to spectral transfer and the wave lower bound.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

/-- Form attached to a smooth pure vector in an irreducible unitary. -/
def pureSpectral : SpectralPred F n := fun σ x φ =>
  σ.rep.Split ∧ ∃ D : FlathData σ,
    D.Good x ∧ (∀ v, x v ∈ (σ.loc v).rep.localSmooth) ∧
    ∃ (w : σ.rep.ASmooth) (R : AutoRealization σ.rep),
      σ.rep.aVal w = D.pure x ∧ φ = R.form w

variable (F n)

/-- Obstruction to a uniform scalar wave estimate (for `n > 0`). -/
def WaveObstacle : Prop :=
  WaveObstacleFor (F := F) (n := n) pureSpectral

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup
