module

public import OAI.NumberTheory.RankCircuits.LT.Base.Signal

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT

/-- Quadratic changing a cube root of unity, or cubic fixing one.

Will supply a relative normal basis with nice trace-Gram matrix. -/
def Flight.Guided {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    (t : Flight F E) : Prop :=
  ∃ ζ : E, ζ^2 + ζ + 1 = 0 ∧
    ((t.d = 2 ∧ t.job ζ ≠ ζ) ∨ (t.d = 3 ∧ t.job ζ = ζ))

end OAI.NumberTheory.RankCircuits.LT
