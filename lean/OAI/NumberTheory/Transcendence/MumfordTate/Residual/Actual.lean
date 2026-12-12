module

public import OAI.NumberTheory.Transcendence.MumfordTate.Residual.Spec
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Sys
public import OAI.NumberTheory.Transcendence.Deep.Absolute.Comparison

/-! # Residual orbits, paper 1 cor:C-residual -/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.MumfordTate.Residual

def Actual : Prop := Result (Geometric Deep.comparisonPP)

end OAI.NumberTheory.Transcendence.MumfordTate.Residual
