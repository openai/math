module

public import OAI.NumberTheory.Transcendence.MumfordTate.Residual.Actual
public import OAI.NumberTheory.Transcendence.MumfordTate.G.ModelTheorem
public import OAI.NumberTheory.Transcendence.MumfordTate.E.Qualitative
import OAI.NumberTheory.Transcendence.MumfordTate.Residual.Law

/-! # Residual orbit theorem via G and E -/

namespace OAI.NumberTheory.Transcendence.MumfordTate.Residual

open Deep

public theorem Actual.assemblyStep [AbsoluteComparison] [G.ModelTheorem] (he : E.Qualitative) :
    Actual :=
  ofComparison (G.ModelTheorem.final comparisonPP).comparison he

end OAI.NumberTheory.Transcendence.MumfordTate.Residual
