module

public import OAI.NumberTheory.Transcendence.MumfordTate.H.SystemsTheorem
public import OAI.NumberTheory.Transcendence.MumfordTate.G.ModelTheorem
public import OAI.NumberTheory.Transcendence.MumfordTate.H.SystemsEstablished

namespace OAI.NumberTheory.Transcendence.MumfordTate.H
open Deep

public theorem SystemsTheorem.assemblyStep [AbsoluteComparison] [G.ModelReady]
    (h : SystemsEstablished) : SystemsTheorem := by
  have := G.ModelReady.ready comparisonPP
  exact h _ _ comparisonPP.established

end OAI.NumberTheory.Transcendence.MumfordTate.H
