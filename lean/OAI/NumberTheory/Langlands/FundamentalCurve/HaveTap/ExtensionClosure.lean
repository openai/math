module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Extension
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveOrbitPersistence.OrbitPersistence
import OAI.NumberTheory.Langlands.FundamentalCurve.CompactPersistenceClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalMPAPI.EvalMPClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ResolutionAPI.DryClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedUniqueAPI.UniqueClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.Spot
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveWindowDepth.Window

/-! Closure for windows in P3 det:axis(4). -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith

public theorem HaveTap.proved : HaveTap := by
  exact @haveTap ResolutionAPI.proved_false BasedUniqueAPI.proved HaveOrbitPersistence.proved
    compactPersistenceAPI EvalMPAPI.proved HaveSpot.proved HaveWindowDepth.proved

end OAI.NumberTheory.Langlands.FundamentalCurve
