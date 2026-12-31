module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Passive
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.PassiveClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveCanSpec.CanSpecClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.ClosureGauge

/-!
# Passive coefficient closure
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections

theorem passiveFull : PassiveAPI := by
  let := Arith.HaveCanSpec.proved
  let := Comp.twistAPI
  apply passiveClosure
  intro B _ w H G _ S h ok c L K a b
  exact h.unique ok c a b

end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
