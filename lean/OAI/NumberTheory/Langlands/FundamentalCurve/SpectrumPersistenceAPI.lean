module

public import OAI.NumberTheory.Langlands.PointPersistence
import OAI.NumberTheory.Langlands.FundamentalCurve.SpectrumPersistence.SpectrumPersistence

/-! Closure module for `SpectrumPersistenceAPI`. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith

public theorem SpectrumPersistenceAPI.proved : SpectrumPersistenceAPI := by
  have := SpectrumPersistence.proved
  infer_instance

end OAI.NumberTheory.Langlands.FundamentalCurve
