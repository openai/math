module

public import OAI.NumberTheory.Transcendence.MixedTate.Andre.Op
public import OAI.NumberTheory.Transcendence.MixedTate.Andre.NMotivated

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.MixedTate.Andre

open Betti

/-- Characterization by invariance under natural operations. -/
def FixedCriterion : Prop :=
  ∀ (X : SP) (i : ℤ) (x : X.H ℚ i), x ∈ X.motivated i ↔
    ∀ g : Op, g.chi = 1 →
      g.act X i (extendH ℚ ℂ X.pt i x) = extendH ℚ ℂ X.pt i x

end OAI.NumberTheory.Transcendence.MixedTate.Andre
