module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.Scene
public import OAI.NumberTheory.Langlands.AF.Generates
import OAI.NumberTheory.Langlands.LineNear

/-!
# Bare-mode envelopes
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.Scene

open ArithmeticIntersections Arith

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
    {J : Type} [Finite J] {y : J} {L : T.Level} {S : Scene y L .bare}

lemma Good.bare_line (h : S.Good) (p) : S.line p = 0 := by
  rw [show p = 0 from Label.ext (p.bare rfl), h.lines.zero]

private lemma Good.bare_eval (h : S.Good) {X} (e : LineExpr (Label y L .bare) X) :
    e.eval S.F.toAF S.line = (S.F.toAF.bundle X).form := by
  induction e with
  | wire => rfl
  | shift p _ ih => rw [LineExpr.eval, ih, h.bare_line, zero_vadd]
  | bip _ _ ih₁ ih₂ => rw [LineExpr.eval, ih₁, ih₂, AF.bipForm_wire]

theorem Good.bare_formGenerates (h : S.Good) : S.F.FormGenerates false where
  generic := h.generates.generic
  forms Y M := by
    obtain ⟨X, e, g⟩ := h.generates.forms M
    rw [h.bare_eval] at g
    exact ⟨X,g⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.Scene
