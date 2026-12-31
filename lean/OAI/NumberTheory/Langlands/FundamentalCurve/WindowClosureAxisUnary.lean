module

public import OAI.NumberTheory.Langlands.FundamentalCurve.WindowAxisUnary

import OAI.NumberTheory.Langlands.FundamentalCurve.VerticalConclusion
import OAI.NumberTheory.Langlands.FundamentalCurve.ActiveWindowCore.Active

namespace OAI.NumberTheory.Langlands.FundamentalCurve

public theorem HaveAxisUnary.proved : HaveAxisUnary := by
  exact @HaveAxisUnary.make ActiveWindowCore.proved

public theorem HaveVertical.proved : HaveVertical := by
  exact @HaveVertical.make ActiveWindowCore.proved

end OAI.NumberTheory.Langlands.FundamentalCurve
