module

public import OAI.NumberTheory.Langlands.LevelRegular
import OAI.NumberTheory.Langlands.FundamentalCurve.CompletionClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Resolutions.ResolutionClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RegularResolutionAPI.RegularClosure
import OAI.NumberTheory.Langlands.BaseFormCompleteAPI.FormCompleteClosure

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections

public theorem HorizontalAPI.proved : HorizontalAPI := by
  exact @HorizontalAPI.mk TowerRegularAPI.proved Arith.Resolutions.proved
    Arith.RegularResolutionAPI.proved BaseFormCompleteAPI.proved

end OAI.NumberTheory.Langlands.FundamentalCurve
