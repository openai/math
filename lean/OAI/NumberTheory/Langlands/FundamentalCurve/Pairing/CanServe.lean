module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Workshop
public import OAI.NumberTheory.Langlands.FundamentalCurve.Topology
public import OAI.NumberTheory.Langlands.FundamentalCurve.Game.CurveRules
public import OAI.NumberTheory.Langlands.FundamentalCurve.Game.GraphRules
public import OAI.NumberTheory.Langlands.FundamentalCurve.Ground.ContactRules

/-! # Service assembly API -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pairing
open CategoryTheory Sites Forms HeckeLFunctions Lift

variable {k : Type} [Field k] [Points k]

class CanServe (k : Type) [Field k] [Points k] : Prop where
  stack {K : Kit k} [K.G.Top] {m : Metering K} :
    Workshop m → K.g.SingleRules K.s → ∀ o, StackService m o
  curve {K : Kit k} [K.G.Top] {m : Metering K}
    [K.G.Places] [K.G.IntersectionRules] [K.g.GraphRules] :
    Workshop m → K.g.CurveRules K.s → ∀ o, CurveService m o

end OAI.NumberTheory.Langlands.FundamentalCurve.Pairing
