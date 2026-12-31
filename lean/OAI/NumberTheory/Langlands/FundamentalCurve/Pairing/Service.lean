module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Metering.Enabled
public import OAI.NumberTheory.Langlands.FundamentalCurve.Game.Funded
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Gamma
public import OAI.NumberTheory.Langlands.FundamentalCurve.Game.LiftSetupRules
public import OAI.NumberTheory.Langlands.OrdersVisible

/-! # Hypotheses for constructing lifts -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pairing
open CategoryTheory Sites Forms HeckeLFunctions Lift

variable {k : Type} [Field k] [Points k]

variable {K : Kit k} [ContinuousConstSMul K.G.Z K.G.Pt]
variable {m : Metering K} {o : K.G.Retained}

omit [ContinuousConstSMul K.G.Z K.G.Pt] in
/-- Unary chart input: funding and local scalar recovery. -/
structure Authorized (m : Metering K) (d : Deco K.unaryChart) : Prop where
  sponsored : K.g.Sponsored K.s d
  recovers : (m.marking _).Recovers d

variable (m o)

/-- Hypotheses for X. -/
structure StackService : Prop where
  orders : K.g.SingleOrderRules K.s
  sees : K.g.Sees K.s
  setup : K.g.XSetupRules K.s
  enabled : m.Enabled
  authorized : Authorized m ((K.g.xSetup K.s o).dec (K.g.origin _))

/-- Hypotheses for C. -/
structure CurveService : Prop where
  orders : K.g.OrderRules K.s
  sees : K.g.SeesCurve K.s
  setup : K.g.SetupRules K.s
  playable : K.g.Playable
  tubeLaw : (K.g.curve false).TubeLaw
  enabled : m.Enabled
  authorized (r) : Authorized m ((K.g.cSetup r K.s o).dec (K.g.board r true _))

end OAI.NumberTheory.Langlands.FundamentalCurve.Pairing
