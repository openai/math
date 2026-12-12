module

public import OAI.NumberTheory.Transcendence.MumfordTate.G.ModelTheorem
public import OAI.NumberTheory.Transcendence.MumfordTate.G.TheoremG
public import OAI.NumberTheory.Transcendence.MumfordTate.G.TheoremB
public import OAI.NumberTheory.Transcendence.MumfordTate.G.TheoremD

/-! Assembly for comparison and rigidity. -/

public section

namespace OAI.NumberTheory.Transcendence.MumfordTate

open Deep G

theorem G.TheoremG.assemblyStep [AbsoluteComparison] [ModelTheorem]
    (h : ActualSystems.Theorem) : TheoremG :=
  ⟨ModelTheorem.final _, h _⟩

theorem G.ReadyExists.assemblyStep [AbsoluteComparison] [ModelReady] : ReadyExists :=
  ⟨comparisonPP, ModelReady.ready _⟩

theorem B.TheoremB.assemblyStep [AbsoluteComparison] [ModelReady] (hb : B.Fixed) :
    B.TheoremB := by
  have := ModelReady.ready comparisonPP
  have h := comparisonPP.established
  intro _ _ _ X hx
  exact h.toRealGeo.fixedVector hb h.measuredB X hx

theorem D.TheoremD.assemblyStep [AbsoluteComparison] [ModelReady] (hd : D.Claim) :
    D.TheoremD := by
  have := ModelReady.ready comparisonPP
  have h := comparisonPP.established
  exact (hd _ _ h.toGeoClosed h.measures).2.2

end OAI.NumberTheory.Transcendence.MumfordTate
