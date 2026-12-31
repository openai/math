module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Detection.API
import OAI.NumberTheory.Langlands.HeckeLFunctions.Detection.Single
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveShadow.Shadow
import OAI.NumberTheory.Langlands.FundamentalCurve.HavePricing.MeterClosureBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.HeatProof
import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Overlap.HaveApartClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.HavePointCore
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ResolutionAPI.DryClosure
import OAI.NumberTheory.Langlands.HeckeLFunctions.Axes.CriterionProof

public section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Detection

open ArithmeticIntersections FundamentalCurve

theorem Single.proved : Single := by
  have := HaveShadow.proved
  have := HavePricing.proved
  have := haveHeat
  have := Pairing.Overlap.haveApart
  have := HavePointCore.proved
  have := Arith.ResolutionAPI.proved_false
  have := Axes.criterion
  exact single

end OAI.NumberTheory.Langlands.HeckeLFunctions.Detection
