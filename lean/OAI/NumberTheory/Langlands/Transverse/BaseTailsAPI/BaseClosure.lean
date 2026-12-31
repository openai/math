module

public import OAI.NumberTheory.Langlands.Transverse.BaseTailsAPI.BaseTails
import OAI.NumberTheory.Langlands.Transverse.BaseEcho
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralEchoAPI.NeutralClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ECRetAPI.ECRetClosure

/-!
# Closure: BaseTailsAPI
-/

public section

namespace OAI.NumberTheory.Langlands.Transverse

open ArithmeticIntersections

theorem BaseTailsAPI.proved : BaseTailsAPI := by
  exact @baseTailsAPI Arith.NeutralEchoAPI.proved Arith.ECRetAPI.proved

end OAI.NumberTheory.Langlands.Transverse
