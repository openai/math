module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.ActiveValid

/-!
# Realizability assumptions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open scoped Ac

open ArithmeticIntersections

open WireSys Arith

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {I J : Type} [Finite I] [Finite J]
  {y : J} {X Y : B.R.N}

class Realizable (T : Tower B) : Prop where
  active {J : Type} [Finite J] (y : J) : ∃ e : T.Active y, e.Valid
  clear (J : Type) [Finite J] : ∃ e : T.Realization J, e.AllClear

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
