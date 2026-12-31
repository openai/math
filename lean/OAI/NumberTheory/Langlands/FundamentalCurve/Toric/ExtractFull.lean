module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Interface
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.TwistAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveCanSpec.CanSpecClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveGroupingKit
import OAI.NumberTheory.Langlands.OC.GlobalClosure
import OAI.NumberTheory.Langlands.OC.RankClosure
import OAI.NumberTheory.Langlands.OC.WireClosure
import OAI.NumberTheory.Langlands.BoxBoundClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.ExtractClosure

/-!
# Extraction with arithmetic dependencies wired
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections

open _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Comp

theorem extractFull [TwistAPI] : ExtractAPI := by
  let := Arith.HaveCanSpec.proved
  let := Arith.haveGroupingKit
  let := OC.pathAPI
  let := OC.rankAPI
  let := OC.wireAPI
  let := boxBound
  exact extractClosure

theorem axesFull : AxesAPI := by
  let := Arith.HaveCanSpec.proved
  let := Arith.haveGroupingKit
  let := OC.pathAPI
  let := OC.rankAPI
  let := OC.wireAPI
  let := boxBound
  exact axesClosure

end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
