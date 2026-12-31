module

public import OAI.NumberTheory.Langlands.FundamentalCurve.PointSpectrumPersistence
import OAI.NumberTheory.Langlands.FundamentalCurve.PointTheorems
import OAI.NumberTheory.Langlands.FundamentalCurve.PersistenceClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.LieRange.LieRange
import OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap.InterpolationClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedLifts.LiftClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveCanSpec.CanSpecClosure

/-! Closure module for `SpectrumPersistence`. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith

public theorem SpectrumPersistence.proved : SpectrumPersistence := by
  have := BasedLifts.proved
  exact @Persist.assembly PointTheorems.proved PersistenceAPI.proved LieRange.proved
    TapeMap.PhaseAPI.proved (BasedLifts.api _) HaveCanSpec.proved

end OAI.NumberTheory.Langlands.FundamentalCurve
