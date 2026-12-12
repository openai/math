module

public import OAI.NumberTheory.Transcendence.MumfordTate.H.AJAssembleLaws
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.SysTheory
public import OAI.NumberTheory.Transcendence.MumfordTate.G.ModelTheorem
public import OAI.NumberTheory.Transcendence.Deep.Absolute.Comparison

/-! System for AJ -/

public section

namespace OAI.NumberTheory.Transcendence.MumfordTate.H.AJ

open Deep

theorem SysReadyExists.assemblyStep
    [SysTheory] [G.ModelReady] [AbsoluteComparison] :
    SysReadyExists :=
  ⟨comparisonPP, inferInstance, G.ModelReady.ready comparisonPP⟩

end OAI.NumberTheory.Transcendence.MumfordTate.H.AJ
