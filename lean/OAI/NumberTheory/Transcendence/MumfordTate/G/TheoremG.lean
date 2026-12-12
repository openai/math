module

public import OAI.NumberTheory.Transcendence.MumfordTate.G.FinalDefs
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Actual
public import OAI.NumberTheory.Transcendence.Deep.Absolute.Comparison


@[expose] public section

namespace OAI.NumberTheory.Transcendence.MumfordTate.G

open Deep

structure TheoremG : Prop where
  comparison : Final (Geometric comparisonPP) tateSys
  applicability : ActualSystems comparisonPP

end OAI.NumberTheory.Transcendence.MumfordTate.G
