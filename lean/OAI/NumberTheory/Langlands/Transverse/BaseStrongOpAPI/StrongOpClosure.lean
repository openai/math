module

public import OAI.NumberTheory.Langlands.Transverse.BaseStrongOpAPI.StrongOpAPI
import OAI.NumberTheory.Langlands.Transverse.StrongBoth
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralEchoAPI.NeutralClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ECRetAPI.ECRetClosure
import OAI.NumberTheory.Langlands.Transverse.Closure
import OAI.NumberTheory.Langlands.Transverse.BaseStrongAPI.StrongClosure

/-!
# Closure: BaseStrongOpAPI
-/

public section

namespace OAI.NumberTheory.Langlands.Transverse

open ArithmeticIntersections

theorem BaseStrongOpAPI.proved : BaseStrongOpAPI := by
  exact @strong_op_of_strong Arith.NeutralEchoAPI.proved Arith.ECRetAPI.proved
    approxAPI BaseStrongAPI.proved

end OAI.NumberTheory.Langlands.Transverse
