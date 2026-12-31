module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.LinearMoves
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Raw

/-! # From clear to raw -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open Spindle ArithmeticIntersections

theorem linear_amber {I : Type} [Serre.Available.{0}] (U : UFrame I) {R : Arith} [R.NeutralTensor]
    [Space R.N] [Space R.G] [SpaceTensor R.N] [SpaceTensor R.G]
    (h : Linear R.nGen) : Linear (amber U R).toAF :=
  linear_send (clearPlan U R) (rawPlan U R) _ (amber_pass U R)
    fun i => (linear_eval (clearPlan U R) i).seq h

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
