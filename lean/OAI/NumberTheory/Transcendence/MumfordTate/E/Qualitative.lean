module

public import OAI.NumberTheory.Transcendence.MumfordTate.E.GeoDefs
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Sys
public import OAI.NumberTheory.Transcendence.Deep.Absolute.Comparison

/-! # Qualitative theorem E -/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.MumfordTate.E

/-- Paper 1, qualitative conclusions of thm:E for geometric systems. -/
def Qualitative : Prop :=
  GeometricTheorem (Geometric Deep.comparisonPP)

end OAI.NumberTheory.Transcendence.MumfordTate.E
