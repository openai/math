module
public import OAI.NumberTheory.RankCircuits.NSA.Legal

/-!
# A spelling of `legal` suitable for a simp discharger
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA
open NSA

/-- Variant of `legal` for use as a simp discharger. Also tries to unfold
`autoParam`. Example: `simp (disch := licit)`. -/
scoped macro &"licit" : tactic =>
  `(tactic| ((try unfold autoParam); with_unfolding_all legal))

end OAI.NumberTheory.RankCircuits.NSA
