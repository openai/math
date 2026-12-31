module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.SeedAPI.Seed
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.StampAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.TwistAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveSunClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveGroupingKit
import OAI.NumberTheory.Langlands.OC.GlobalClosure
import OAI.NumberTheory.Langlands.OC.RankClosure
import OAI.NumberTheory.Langlands.OC.WireClosure
import OAI.NumberTheory.Langlands.BoxBoundClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveFiniteClosure
import OAI.NumberTheory.Langlands.EN.ReadingComparisonClosure
import OAI.Optimization.Langlands.Thermal.Closure
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.SeedClosure

/-!
# Return (i) via beacon and detection
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Optimization.Langlands

open _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Comp

theorem seedFull [TwistAPI] [StampAPI] : SeedAPI := by
  let := Arith.haveSun
  let := Arith.haveGroupingKit
  let := OC.pathAPI
  let := OC.rankAPI
  let := OC.wireAPI
  let := boxBound
  let := haveFinite
  let := EN.readingComparisonResults
  exact seedClosure Thermal.packing

end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
