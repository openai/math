module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.Witness

/-!
# Scene predicate
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Vertical

open ArithmeticIntersections Arith Tower TimeGroup _root_.MeasureTheory
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {J : Type} [Finite J] {y : J}
    {L : T.Level} {a : Mode}

/-- Our chosen worlds. Good with one witness to start with.
This is enough for rigidity, change-of-realization, and
maps between any such scenes. -/
structure Scene.Fit (S : Scene y L a) : Prop extends S.Good where
  lit : ∃ (e : T.Active y) (d : e.Diagonal) (f : BasedMap S.F e.F),
    e.Valid ∧ d.Good ∧ S.Witness d f

end OAI.NumberTheory.Langlands.FundamentalCurve.Vertical
