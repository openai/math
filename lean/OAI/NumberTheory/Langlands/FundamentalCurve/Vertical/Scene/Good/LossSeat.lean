module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.Witness
public import OAI.NumberTheory.Langlands.ResolutionMinus
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Screen.Booth
import OAI.NumberTheory.Langlands.FundamentalCurve.Seat.SeatSpan
import OAI.NumberTheory.Langlands.AF.ExprGenerates.MinusGen

/-!
# Integral wire generation for a loss scene
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Vertical

open ArithmeticIntersections Arith Tower TimeGroup _root_.MeasureTheory
open scoped Ac

namespace Scene.Good

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {J : Type} [Finite J] {y : J}
    {L : T.Level} {S : Scene y L .loss} (h : S.Good)

include h

theorem line_nonpos (p) : S.line p ≤ 0 := by
  rw [← h.lines.zero, h.lines.le_iff]
  exact fun i => Filter.Eventually.of_forall (p.negative (by decide) i)

theorem minus : S.F.MinusGenerates (Set.range S.line) := by
  refine h.generates.minus ?_ (fun i => ⟨i,rfl⟩)
  exact ⟨⟨_, h.lines.zero⟩,
    by rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩; exact ⟨_, h.lines.add i j⟩,
    by rintro _ ⟨i,rfl⟩; exact h.line_nonpos i⟩

def booth {e : T.Active y} [e.Valid] {d : e.Diagonal} {r}
    (k : S.Witness d r) : S.Booth S.seat where
  e := e
  r := r
  lit := k.toLitBy
  L := L
  shows := h.shows
  degree := h.degree
  seat := h.seat
  dense := by exact Seat.coherent_dense _ h.minus

end Scene.Good
end OAI.NumberTheory.Langlands.FundamentalCurve.Vertical
