module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Library

/-! Unary/powers output of geometric placement and descent. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pairing

variable {k : Type} [Field k] [Forms.Points k]
  {K : Kit k} [ContinuousConstSMul K.G.Z K.G.Pt]

structure StackPlays (m : Metering K) (o : K.G.Retained) : Prop where
  localizes : K.unaryStage.Localizes 1 K.s
  stack : StackService m o
  stackBook : StackBook m o

structure CurvePlays (m : Metering K) (o : K.G.Retained) : Prop
    extends StackPlays m o where
  curve : CurveService m o
  curveBook : CurveBook m o
  leaves : K.g.Leaves K.s o K.H (m.xLeaf o) (m.cLeaf o) (m.powerLeaf o)

end OAI.NumberTheory.Langlands.FundamentalCurve.Pairing
