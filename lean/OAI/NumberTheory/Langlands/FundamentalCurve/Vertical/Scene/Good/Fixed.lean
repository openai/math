module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.Scene.SceneMaps
import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.Scene.Tracks.Horizontal
import OAI.NumberTheory.Langlands.FactorDenseIso

/-!
# Trivial vertical motion on horizontal coefficients
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Vertical

open ArithmeticIntersections Arith Tower TimeGroup _root_.MeasureTheory
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {J : Type} [Finite J] {y : J}
    {L : T.Level} {a : Mode}

open Seat.Change

theorem Scene.Good.fixed {S : Scene y L a} (h : S.Good) : S.VerticalFixed := by
  intro z f hf
  obtain ⟨i,hi⟩ := h.seat.dense.exists_tensor_iso
    (h := S.seat.i.seq f.cT) (h.seat.exact.seq f.exactC) h.seat.exact
    (matchIso _ _ f) (by
      intro X p
      obtain ⟨q,hq,e⟩ := hf.matchCut h h p
      have eq : S.seat.cut q = S.seat.cut p := by
        apply S.see_injective
        rw [← e,hf.cut _,Move.emb_motion]
        exact T.mem_const.mp ((h.horizon _).mp ⟨p,rfl⟩).2 z
      exact hq.trans (congrArg _ ((h.seat.cut_le.mp eq.le).antisymm (h.seat.cut_le.mp eq.ge))))
  exact ⟨i,fun X => by simp [hi,matchIso_hom]⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Vertical
