module

public import OAI.NumberTheory.Langlands.Transverse.BaseStrongAPI
import OAI.NumberTheory.Langlands.Transverse.StrongBoth
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralEchoAPI.NeutralClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ECRetAPI.ECRetClosure
import OAI.NumberTheory.Langlands.Transverse.Closure
import OAI.NumberTheory.Langlands.DescentClosure

/-!
# Closure: BaseStrongAPI
-/

public section

namespace OAI.NumberTheory.Langlands.Transverse

open ArithmeticIntersections

theorem BaseStrongAPI.proved : BaseStrongAPI := by
  apply @strong_of_sizes Arith.NeutralEchoAPI.proved Arith.ECRetAPI.proved
    approxAPI
  intro B _ _ r hr
  rcases hr.eq_or_lt with h | h
  · exact ⟨0, (len B.R.N).zero.trans h⟩
  · obtain ⟨A, hn, hr⟩ := (BaseDescentAPI.proved.scope B).2.2 r h
    exact ⟨hn.inN, hr⟩

end OAI.NumberTheory.Langlands.Transverse
