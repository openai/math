module

public import OAI.NumberTheory.Langlands.FundamentalCurve.HaveComponent.Have

import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Glide
import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.LevelPoint
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveGroupingKit

/-! Component theorem closure. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections

public theorem HaveComponent.proved : HaveComponent := by
  let := Arith.haveGroupingKit
  exact Comp.glide @Comp.LevelPoint.proved

end OAI.NumberTheory.Langlands.FundamentalCurve
