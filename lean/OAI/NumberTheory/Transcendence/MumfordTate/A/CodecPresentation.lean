module

public import OAI.NumberTheory.Transcendence.MumfordTate.A.CodecExpression

/-!
# Expression format presenting a given system
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective.Codec

open MumfordTate Groups Deep

/-- Code is expression and frame data, in the given numbering. -/
def presentation (pp : PP) {K : IntermediateField ℚ ℂ}
    {n : Type} [DecidableEq n] [Fintype n]
    (l : Label n) (X : Sys K n) : Format :=
  provide fun e : Expr K (.of l) =>
    require (e.Fits pp X) (e.input ∧ₙ e.frames pp X)

end OAI.NumberTheory.Transcendence.Effective.Codec
