module

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceSeq
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormTransport
public import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.Scene
public import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.Move.MovePremise
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedSeq

/-!
# Recognizing the maps of vertical categories
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Vertical

open ArithmeticIntersections Arith Tower TimeGroup _root_.MeasureTheory
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
  {I J : Type} [Finite I] [Finite J] {x : I} {y : J}
  {L M : T.Level} {a b : Mode}

namespace Scene

variable (S : Scene x L a) (U : Scene y M b)

/-- Specification of maps. Changes on wire cuts and lines. -/
structure Tracks (hl : L ≤ M) (ha : a ≤ b) (m : Move T x y)
    (f : BasedTMap S.F U.F) : Prop where
  cut : S.Across U.toScreen m.emb f
  line (i) : f.unitForm (S.line i) = U.line (m.label hl ha i)
  deg (X) : U.R.deg (f.c X) = m.factor * S.R.deg X
  rank (X) : U.R.rank (f.g X) = S.R.rank X


theorem tracks_id : S.Tracks S le_rfl le_rfl .id (.id S.F) where
  cut _ _ := by simp
  line i := by
    rw [show Move.id.label le_rfl le_rfl i = i from Label.ext (Move.pat_id _),
      BasedTMap.id_toTMap, TMap.unitForm, Map.id_form]
    exact Form.reframe_refl _
  deg X := (by simp [Move.factor, Move.id, Move.motion]; rfl)
  rank _ := rfl

theorem unit_seq {R R' R'' : Arith} (f : TMap R R') (g : TMap R' R'') (u) :
    (f.seq g).unitForm u = g.unitForm (f.unitForm u) := by
  unfold TMap.unitForm
  rw [g.form_reframe, ← Form.reframe_trans]
  exact congrArg (Form.reframe · (f.seq g).tg.unit.symm) (f.seq_form g.toAddMap u)


variable {S U} {m : Move T x y} {hl : L ≤ M} {ha : a ≤ b} {f : BasedTMap S.F U.F}

theorem Tracks.seq {K : Type} [Finite K] {z : K} {N : T.Level} {c : Mode}
    {V : Scene z N c} {n : Move T y z}
    {hl' : M ≤ N} {ha' : b ≤ c} {g : BasedTMap U.F V.F}
    (hf : S.Tracks U hl ha m f) (hg : U.Tracks V hl' ha' n g) :
    S.Tracks V (hl.trans hl') (ha.trans ha') (m.seq n) (f.seq g) where
  cut _ p := by simp [hg.cut _, hf.cut _, Move.emb_seq]
  line i := by
    rw [BasedTMap.seq_toTMap, unit_seq, hf.line, hg.line]
    exact congrArg _ (Label.ext (Move.pat_seq ..).symm)
  deg X := by
    change V.R.deg (g.c (f.c X)) = _
    rw [hg.deg, hf.deg]
    simp [Move.factor, Move.seq, m.maps, scale_mul]
    rw [mul_left_comm, mul_assoc]
  rank X := (hg.rank _).trans (hf.rank X)

end Scene
end OAI.NumberTheory.Langlands.FundamentalCurve.Vertical
