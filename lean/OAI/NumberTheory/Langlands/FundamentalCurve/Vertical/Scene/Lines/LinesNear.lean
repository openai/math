module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.Scene
public import OAI.NumberTheory.Langlands.LineNear

/-!
# Expression rationality
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Vertical

open ArithmeticIntersections Arith Tower TimeGroup _root_.MeasureTheory
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {J : Type} [Finite J] {y : J}
    {L : T.Level} {a : Mode}

namespace Scene.Lines

variable {S : Scene y L a} (h : S.Lines)

include h

theorem near (i) : edist (S.line i) 0 < ⊤ := by
  rw [← h.zero]
  have g := (h.glb i 0).1
  exact Form.edist_lt_of_common_lower (g (by simp)) (g (by simp))

theorem rational {X} (E : LineExpr (Label y L a) X) (p : (S.bundle X).Cut) :
    (E.eval S.F.toAF S.line).Rational p ↔ (S.bundle X).Rational p := by
  rw [Form.rational_iff_of_edist_lt (E.edist_lt _ h.near),Bundle.rational_form]

end Scene.Lines

end OAI.NumberTheory.Langlands.FundamentalCurve.Vertical
