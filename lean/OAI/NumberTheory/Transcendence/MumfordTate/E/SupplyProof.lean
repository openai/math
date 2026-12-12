module

public import OAI.NumberTheory.Transcendence.MumfordTate.G.ModelTheorem
public import OAI.NumberTheory.Transcendence.MumfordTate.E.MeasureOrbitDefs
public import OAI.NumberTheory.Transcendence.MumfordTate.E.Supply
public import OAI.NumberTheory.Transcendence.MumfordTate.E.Qualitative
import OAI.NumberTheory.Transcendence.MumfordTate.E.Common

/-! # Assembly: qualitative theorem E -/

public section

namespace OAI.NumberTheory.Transcendence.MumfordTate.E

theorem Supply.assemblyStep [G.ModelReady] (he : EtOrbitTheorem) : Supply := by
  intro pp _
  have := G.ModelReady.ready pp
  have h := he _ _ pp.established.toGeoClosed pp.established.measures
  exact ⟨h, h.motion, h.geometric⟩

theorem Qualitative.assemblyStep [Deep.AbsoluteComparison] (hs : Supply) :
    Qualitative :=
  (hs Deep.comparisonPP).2.2

end OAI.NumberTheory.Transcendence.MumfordTate.E
