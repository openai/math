module

public import OAI.NumberTheory.Transcendence.MumfordTate.H.SystemsCalc
public import OAI.NumberTheory.Transcendence.MumfordTate.G.Established
public import OAI.NumberTheory.Transcendence.MumfordTate.E.MeasureOrbitDefs

@[expose] public section

namespace OAI.NumberTheory.Transcendence.MumfordTate.H

/-- Combine comparison, orbit and finiteness machinery on the same inputs
as §G. -/
def SystemsEstablished : Prop :=
  ∀ geo t, G.Established geo t → SystemsResults geo

theorem SystemsEstablished.assemblyStep (hG : G.EstablishedComparison)
    (hE : E.EtOrbitTheorem) (hH : SystemsCalc) :
    SystemsEstablished := by
  intro geo t h
  exact hH geo h.toGeoClosed (hG geo t h) (hE geo t h.toGeoClosed h.measures)

end OAI.NumberTheory.Transcendence.MumfordTate.H
