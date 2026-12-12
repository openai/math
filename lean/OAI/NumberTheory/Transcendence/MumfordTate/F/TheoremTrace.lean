module

public import OAI.NumberTheory.Transcendence.MumfordTate.F.Final
public import OAI.NumberTheory.Transcendence.Deep.Absolute.Comparison


@[expose] public section

namespace OAI.NumberTheory.Transcendence.MumfordTate.F

/-- The trace theorem (thm:F) in extended form. -/
def TraceTheorem : Prop :=
  Claims Deep.comparisonPP

end OAI.NumberTheory.Transcendence.MumfordTate.F
