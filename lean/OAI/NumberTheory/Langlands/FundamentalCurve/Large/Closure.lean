module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Large.Upgrade
import OAI.NumberTheory.Langlands.FundamentalCurve.Large.Result
import OAI.NumberTheory.Langlands.FundamentalCurve.Cover
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveCurve.CurveClosureBasic

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Large

public theorem upgrade {B : Base} [B.Valid] [B.R.NeutralTensor]
    (T : Tower B) [T.Valid] [SecondCountableTopology T.K] : Upgrade T := by
  have _ := HaveCurve.proved
  exact upgrade_of HaveUnarySimple.proved HaveOverSimple.proved T

end OAI.NumberTheory.Langlands.FundamentalCurve.Large
