module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SpotAPI
public import OAI.NumberTheory.Langlands.Valid

/-! # Evaluation depth calculus for valid bases -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

class HaveSpot : Prop where
  spot (B : Base) [B.Valid] : B.R.Spot

attribute [instance] HaveSpot.spot
