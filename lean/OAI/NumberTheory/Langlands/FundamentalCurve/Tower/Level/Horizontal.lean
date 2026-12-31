module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion.PrimeHorizontal
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.System

/-! Horizontal resolution at any level. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ArithmeticIntersections

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} (L : T.Level)

/-- Horizontal resolution. -/
abbrev horiz (close : Bool) := L.D.sub.horiz close

/-- Uncompleted horizontal arithmetic. -/
abbrev H : Arith := (L.horiz false).R

/-- Horizontal arithmetic with form completion. -/
abbrev horizontal : Arith := (L.horiz true).R

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
