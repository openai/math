module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.Scene
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Screen.LitBy.ScreenLit
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Active.Diagonal

/-!
# Realization on diagonal lines
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Vertical

open ArithmeticIntersections Arith Tower TimeGroup _root_.MeasureTheory
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
  {I J : Type} [Finite I] [Finite J] {x : I} {y : J}
  {L M : T.Level} {a b : Mode}

/-- Diagonal line of a pattern, in an active realization. -/
def witnessLine {e : T.Active y} (d : e.Diagonal) (p : Pattern T y) : e.R.UnitForm :=
  ∑ᶠ i : {i // i ≠ y}, ((d.lines i.1 i.2).path (p.gain i) 1 + d.negative i.1 i.2 (p.loss i))

/-- Realization respecting wire cuts, lines, cut degrees and slopes. -/
structure Scene.Witness (S : Scene y L a) {e : T.Active y} (d : e.Diagonal)
    (f : BasedMap S.F e.F) : Prop extends S.LitBy e f where
  line (i) : f.unitForm (S.line i) = witnessLine d i.pat

end OAI.NumberTheory.Langlands.FundamentalCurve.Vertical
