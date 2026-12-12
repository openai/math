module

public import OAI.NumberTheory.Transcendence.MumfordTate.Companions.Final
public import OAI.NumberTheory.Transcendence.Deep.Absolute.Comparison


@[expose] public section

namespace OAI.NumberTheory.Transcendence.MumfordTate.Companions

/-- The companions theorem and the parameter theorem (thm:C and thm:C-parameters). -/
def CompanionsTheorem : Prop :=
  Claims Deep.comparisonPP

end OAI.NumberTheory.Transcendence.MumfordTate.Companions
