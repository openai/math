module

public import OAI.NumberTheory.Langlands.FundamentalCurve.OrbitsIntrinsic
import OAI.NumberTheory.Langlands.FundamentalCurve.IntrinsicProof
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveTimetable.Timetable
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveCompact.Compact
import OAI.NumberTheory.Langlands.FundamentalCurve.EvalPointKit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SlopeTensor.EvalProfileTensor

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith

attribute [local instance]
  HaveTimetable.proved HaveCompact.proved EvalPointKit.proved SlopeTensor.proved

public theorem HaveIntrinsic.proved : HaveIntrinsic := by
  refine ⟨?_⟩
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a
  exact Carriage.compare a

end OAI.NumberTheory.Langlands.FundamentalCurve
