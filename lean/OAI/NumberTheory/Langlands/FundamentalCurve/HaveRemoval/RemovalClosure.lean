module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Removal

import OAI.NumberTheory.Langlands.FundamentalCurve.RemovalProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveCanSpec.CanSpecClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ChamberClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SpCylClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveTapeDepth.Depth
import OAI.NumberTheory.Langlands.FundamentalCurve.RectClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.ContactClosureContacts
import OAI.NumberTheory.Langlands.FundamentalCurve.CompletionClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.Active
import OAI.NumberTheory.Langlands.FundamentalCurve.WindowCore.WindowClosureCore
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveDiagActual.DiagActual
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveTight.Tight

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections

public theorem HaveRemoval.proved : HaveRemoval := by
  let := HaveDiagActual.proved
  exact @HaveRemoval.make HaveTight.proved WindowCore.proved rectangleTheory
    Arith.HaveCanSpec.proved HaveMixed.proved Arith.ChamberGrade.proved
    HaveTapeDepth.proved Arith.TangentAPI.proved TowerCompletionAPI.proved
    ProductLawsAPI.proved inferInstance inferInstance

end OAI.NumberTheory.Langlands.FundamentalCurve
