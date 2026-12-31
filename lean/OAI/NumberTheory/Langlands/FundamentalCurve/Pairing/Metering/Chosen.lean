module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.PageLeaf
public import OAI.NumberTheory.Langlands.FundamentalCurve.Game.LiftSetupRules
public import OAI.NumberTheory.Langlands.FundamentalCurve.Game.Board

/-! # Choose leaf data -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pairing
open CategoryTheory Sites Forms HeckeLFunctions Lift

variable {k : Type} [Field k] [Points k]

variable {K : Kit k} [ContinuousConstSMul K.G.Z K.G.Pt]
variable {m : Metering K} {o : K.G.Retained}

namespace Metering

variable (m o)

/-- Leaf proposal on X. -/
def xLeaf : (K.g.xSetup K.s o).Leaf (K.V 1) :=
  leaf _ (K.g.origin _) (K.full (K.ord 1)) m

/-- Leaf proposal on C. -/
def cLeaf : (K.g.cSetup true K.s o).Leaf (K.V 1) :=
  leaf _ (K.g.board true true _) (K.full (K.ord 1)) m

/-- Leaf proposal on powers. -/
def powerLeaf (P : Permission K.G.Z) : (K.g.powerSetup true K.s o P).Leaf (K.V P.n) :=
  leaf _ (K.g.board true true _) (K.full (K.ord P.n)) m

end Metering
end OAI.NumberTheory.Langlands.FundamentalCurve.Pairing
