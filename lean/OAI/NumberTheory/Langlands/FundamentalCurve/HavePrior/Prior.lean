module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Prior

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveCanSpec.CanSpecClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ChamberClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveTapeDepth.Depth
import OAI.NumberTheory.Langlands.FundamentalCurve.RectClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.ContactClosureContacts
import OAI.NumberTheory.Langlands.FundamentalCurve.PriorConclusion
import OAI.NumberTheory.Langlands.FundamentalCurve.WindowCore.WindowClosureCore
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveTight.Tight

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections

public theorem HavePrior.proved : HavePrior := by
  exact @HavePrior.make HaveTight.proved WindowCore.proved rectangleTheory
    Arith.HaveCanSpec.proved HaveMixed.proved Arith.ChamberGrade.proved
    HaveTapeDepth.proved

end OAI.NumberTheory.Langlands.FundamentalCurve
