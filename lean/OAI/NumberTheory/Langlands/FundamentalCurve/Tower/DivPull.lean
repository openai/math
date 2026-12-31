module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Ground.DivPull
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Ground
public import OAI.NumberTheory.Langlands.FundamentalCurve.Valid
import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Frame.PatternLaws.PullExists
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveCurve.CurveClosureBasic

/-! Pullback formulas on the full curve. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower
open Level

public theorem divPull {B : Base} [B.R.NeutralTensor] [B.Valid]
    (T : Tower B) [T.Valid] [SecondCountableTopology T.K] :
    (full (T := T)).ground.DivPull := by
  let := HaveCurve.proved
  have h := (@curveRules B inferInstance T inferInstance (full (T := T)) inferInstance inferInstance).laws true true
  exact h.divPull h.unary_inj h.binary_inj

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
