module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Screen.LitBy.ScreenLit
public import OAI.NumberTheory.Langlands.FundamentalCurve.Surface
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedTI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Seat.SeatBasic

/-!
# Input for capturing vertical cohomology
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Screen

open ArithmeticIntersections Arith _root_.MeasureTheory Filter TimeGroup
open scoped Ac

open Cohom

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
    {J : Type} [Finite J] {y : J} {U : T.Screen y} {s : Seat U.F}

structure Booth (U : T.Screen y) (s : Seat U.F) where
  e : T.Active y
  [valid : e.Valid]
  r : BasedMap U.F e.F
  lit : U.LitBy e r
  L : T.Level
  shows : U.Shows L
  degree : U.Degree
  seat : s.Good
  dense : s.i.SubquotDense

attribute [instance] Booth.valid

namespace Booth

variable (b : U.Booth s)

/-- Tensor frame comparing wires after realization. -/
def frame : TI (s.wire.seq (s.i.seq b.r.cT)) (b.e.F.seq b.e.R.objT) :=
  ((s.ci.post _).trans b.r.cTI).copyEnds (s.wire.seq_assoc ..) rfl

end Booth
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Screen
