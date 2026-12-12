module

public import OAI.NumberTheory.Transcendence.MumfordTate.JLift.TheoremTI
public import OAI.NumberTheory.Transcendence.MumfordTate.JLift.GlobalNodeTI
public import OAI.NumberTheory.Transcendence.MumfordTate.JLift.GeoNode
public import OAI.NumberTheory.Transcendence.MumfordTate.J.Supply

/-! # Assembly: adelic lift over a totally imaginary extension -/

public section

namespace OAI.NumberTheory.Transcendence.MumfordTate.JLift

open Deep

theorem TheoremTI.assemblyStep [AbsoluteComparison]
    (j : Theorem) (t : GlobalLiftTheoryTI) (d : J.PackageSupply) (u : SupplyGeo) :
    TheoremTI :=
  ⟨j,t _ _ (d comparisonPP) (u comparisonPP)⟩

end OAI.NumberTheory.Transcendence.MumfordTate.JLift
