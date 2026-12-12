module

public import OAI.NumberTheory.Transcendence.MumfordTate.JLift.Strong
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Sys
public import OAI.NumberTheory.Transcendence.Deep.Absolute.Comparison

/-! # Lifting the adelic representation

Comparator statement (Paper 1, thm:J-lift). See the metadata
of this section and thm:J (including references for recognition).
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.MumfordTate.JLift

open Deep

/-- **Adelic lift** to the maximal Hodge cover. -/
def Theorem : Prop :=
  Result (Geometric comparisonPP) ∧ Every (Geometric comparisonPP)

end OAI.NumberTheory.Transcendence.MumfordTate.JLift
