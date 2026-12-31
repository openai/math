module

public import OAI.NumberTheory.Langlands.WindowTight

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveCanSpec.CanSpecClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ChamberClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveTapeDepth.Depth
import OAI.NumberTheory.Langlands.FundamentalCurve.ContactClosureContacts
import OAI.NumberTheory.Langlands.FundamentalCurve.TightConclusion
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveCompactArc.CompactArc
import OAI.NumberTheory.Langlands.FundamentalCurve.WindowCore.WindowClosureCore

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections

public theorem HaveTight.proved : HaveTight := by
  exact @HaveTight.make HaveCompactArc.proved WindowCore.proved Arith.HaveCanSpec.proved
    Arith.ChamberGrade.proved HaveMixed.proved HaveTapeDepth.proved

end OAI.NumberTheory.Langlands.FundamentalCurve
