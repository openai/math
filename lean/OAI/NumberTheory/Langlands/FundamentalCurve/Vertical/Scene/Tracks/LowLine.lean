module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.Scene.Tracks
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LineSend
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormShift

/-!
# Sufficiently negative twists in the image
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Vertical

open ArithmeticIntersections Arith Tower TimeGroup _root_.MeasureTheory
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {J : Type} [Finite J] {y : J}
    {L : T.Level} {S : Scene y L .loss} {U : Scene y L .all}
    (h : S.Good) (k : U.Good) {f : BasedTMap S.F U.F}
    (hf : S.Tracks U le_rfl (Mode.le_all _) .id f)

include k hf

theorem Scene.Tracks.low {X} (E : LineExpr (Label y L .all) X) :
    ∃ j : Label y L .all, ∀ i : Label y L .all, i.pat ≤ j.pat →
      ∃ D, f.sendForm D = U.line i +ᵥ E.eval U.F.toAF U.line := by
  induction E with
  | wire X =>
    refine ⟨0,fun i hi => ?_⟩
    let n := Label.loss _ i.at_level hi
    refine ⟨S.line n +ᵥ (S.bundle X).form,?_⟩
    rw [f.sendForm_vadd,f.sendForm_wire,hf.line,show Move.id.label _ _ n = i from
      Label.ext (Move.pat_id _)]
    rfl
  | shift l _ ih =>
    obtain ⟨j,hj⟩ := ih
    refine ⟨.all _ (j.at_level.sub l.at_level),fun i hi => ?_⟩
    rw [LineExpr.eval,← add_vadd, ← k.lines.add]
    exact hj _ (le_sub_iff_add_le.mp hi)
  | bip _ _ ix iy =>
    obtain ⟨j,hj⟩ := ix
    obtain ⟨l,hl⟩ := iy
    refine ⟨j ⊓ l,fun i hi => ?_⟩
    obtain ⟨D,g⟩ := hj i (hi.trans inf_le_left)
    obtain ⟨D',g'⟩ := hl i (hi.trans inf_le_right)
    refine ⟨S.F.bipForm D D',?_⟩
    rw [LineExpr.eval,f.sendForm_bipForm,g,g']
    unfold AF.bipForm
    rw [← Form.vadd_reframe,Form.vadd_bip]

end OAI.NumberTheory.Langlands.FundamentalCurve.Vertical
