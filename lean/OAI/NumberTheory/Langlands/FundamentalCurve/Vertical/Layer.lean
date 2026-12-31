module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.Twin

/-!
# Paired loss hulls
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Vertical

open ArithmeticIntersections Arith Tower TimeGroup _root_.MeasureTheory
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
    {I J : Type} [Finite I] [Finite J] {x : I} {y : J} {X Y : B.R.N}
    (A : T.Atlas) [A.Valid] (e : T.Active x) (r : T.Active y) (m : Move T x y)

/-- Two loss forms whose shadows admit corresponding perfect observations. -/
structure Layer (U : Form (e.F.bundle X).gen) (V : Form (r.F.bundle X).gen) : Prop where
  left : U ≤ (e.F.bundle X).form
  right : V ≤ (r.F.bundle X).form
  twin : Twin A e r m ((e.F.bundle X).shadow U) ((r.F.bundle X).shadow V)

end OAI.NumberTheory.Langlands.FundamentalCurve.Vertical
