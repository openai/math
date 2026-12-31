module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ShadowAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Unary
public import OAI.NumberTheory.Langlands.FundamentalCurve.Scores.ColumnTest

/-! # Unary level law statements -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

class HaveUnaryGates : Prop where
  gates {B : Base} [B.Valid] [B.R.NeutralTensor] {T : Tower B} [T.Valid]
    [SecondCountableTopology T.K] (L : T.Level) : Scores.Gates B.model L.score

attribute [instance] HaveUnaryGates.gates

class HaveColumnTest : Prop where
  test {B : Base} [B.Valid] [B.R.NeutralTensor] {T : Tower B} [T.Valid]
    [SecondCountableTopology T.K] (L : T.Level) : Scores.ColumnTest B.model L.score

attribute [instance] HaveColumnTest.test
