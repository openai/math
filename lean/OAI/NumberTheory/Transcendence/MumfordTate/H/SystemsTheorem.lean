module

public import OAI.NumberTheory.Transcendence.Deep.Absolute.Comparison
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Sys
public import OAI.NumberTheory.Transcendence.MumfordTate.H.Base


@[expose] public section

namespace OAI.NumberTheory.Transcendence.MumfordTate.H

/-- System finiteness and integral extensions for actual geometric systems,
as in §G. -/
def SystemsTheorem : Prop :=
  SystemsResults (Geometric Deep.comparisonPP)

end OAI.NumberTheory.Transcendence.MumfordTate.H
