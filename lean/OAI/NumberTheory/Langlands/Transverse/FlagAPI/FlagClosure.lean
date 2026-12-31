module

public import OAI.NumberTheory.Langlands.Transverse.FlagAPI
import OAI.NumberTheory.Langlands.Transverse.FlagReturn
import OAI.NumberTheory.Langlands.Transverse.Closure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralEchoAPI.NeutralClosure
import OAI.NumberTheory.Langlands.MeasuredOp

/-! # FlagAPI closure -/

public section

namespace OAI.NumberTheory.Langlands.Transverse

open ArithmeticIntersections

theorem FlagAPI.proved : FlagAPI := by
  refine @flagAPI approxAPI Arith.NeutralEchoAPI.proved ?_
  intros
  infer_instance

end OAI.NumberTheory.Langlands.Transverse
