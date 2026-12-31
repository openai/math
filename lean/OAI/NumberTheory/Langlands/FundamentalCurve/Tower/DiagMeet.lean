module

public import OAI.NumberTheory.Langlands.FundamentalCurve.DiagLength

/-!
# Overlap length on the diagonal
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open ArithmeticIntersections Arith _root_.MeasureTheory Filter TimeGroup
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] (T : Tower B)
    {J : Type} [Finite J] {X : B.R.N}

/-- Meet of axes, first horizontal then vertical. -/
def diagMeet (y i : J) (z : T.Z) (s : ℝ) (x a : T.unary.pred X) : ℝ :=
  let p := T.diagRead y i z s
  max s 0 * (T.prod J).mass X -
    Ranked.rk (p.sp (T.axis i x) ⊔ p.sp (T.axis y a))

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
