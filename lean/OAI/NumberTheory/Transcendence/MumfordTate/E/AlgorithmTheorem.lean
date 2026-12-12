module

public import OAI.NumberTheory.Transcendence.MumfordTate.E.ExpressionDefs
public import OAI.NumberTheory.Transcendence.MumfordTate.A.Seed
public import OAI.NumberTheory.Transcendence.Deep.Absolute.Comparison

/-! # Effective theorem E -/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.MumfordTate.E

/-- Paper 1, effective conclusions of thm:E on geometric expressions,
including a final purely étale rational subquotient.

See also the external integer-code version.
-/
def AlgorithmTheorem : Prop :=
  Algorithm (Effective.geoSeed Deep.comparisonPP)

end OAI.NumberTheory.Transcendence.MumfordTate.E
