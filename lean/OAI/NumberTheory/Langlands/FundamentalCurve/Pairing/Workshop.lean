module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Service
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Recovery
public import OAI.NumberTheory.Langlands.FundamentalCurve.Game.GameSeeds
public import OAI.NumberTheory.Langlands.FundamentalCurve.ShadowLoci

/-! # Unary input hypotheses common to stack and curve -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pairing
open CategoryTheory Sites Forms HeckeLFunctions Lift

variable {k : Type} [Field k] [Points k]

variable {K : Kit k} [ContinuousConstSMul K.G.Z K.G.Pt]
variable {m : Metering K} {o : K.G.Retained}

/-- Unary input hypotheses. -/
structure Workshop (m : Metering K) : Prop where
  localizes : K.unaryStage.Localizes 1 K.s
  loci : K.unaryStage.Loci 1 K.s
  seeds : K.g.Seeds K.s
  settled : (m.marking (K.ord 1)).Settled
  enabled : m.Enabled

end OAI.NumberTheory.Langlands.FundamentalCurve.Pairing
