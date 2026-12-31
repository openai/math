module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Arc.Walk.ArcSeam
public import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.ReadChamber

/-!
# Obtaining a subgrade simulation by using a window prefix
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open MeasureTheory
open scoped Ac

variable {C : Ac.{0}} [Tensor C] {S : WireSys C}

namespace WinRead

open ArithmeticIntersections Arith

theorem chamber_seam [RankQuotients.{0}] [ChamberGrade]
    {R : Arith} {v : Place R} (e : v.Eval) (s : Specialization v) [s.Good]
    {F : TFun C R.B} (f : S.Emb (R.wireOver F))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    Nonempty (Seam (chamber e s f b) (chamber e s f (b-a)) a) := by
  have w : a + width (-(b-a)) 0 = width (-b) 0 := by
    rw [width, width, zero_sub, zero_sub, neg_neg, neg_neg,
        max_eq_left (sub_nonneg.mpr hab), max_eq_left (ha.trans hab),
        add_comm, sub_add_cancel]
  obtain ⟨T,i,g⟩ := e.exists_grade ha w.le
  have lo : T.lo = ⊥ := g.lo.trans (e.mark_eq_bot _ _ w.ge)
  exact ⟨{
    up := fun x => (i x).val
    sp := by
      intro X x
      rw [chamber_sp, chamber_sp, g.atSp, PP.Track.val_grade, lo,
        g.hi, PP.Mark.bot_apply, sup_bot_eq]
      rfl
    mark := by
      intro X t
      rw [chamber_mark, g.mark, PP.Track.val_grade, lo, g.hi, PP.Mark.bot_apply, sup_bot_eq]
      rfl
    bot := by intro X; rw [i.app_bot, PP.Track.val_bot, lo]; rfl
    top := by intro X; rw [i.app_top, PP.Track.val_top, g.hi]; rfl
    inf := by intro X x y; rw [i.app_inf]; rfl
    sup := by intro X x y; rw [i.app_sup]; rfl
    map := by
      intro X Y r x
      change (i ((e.chamber _ _).map (F.map r) x)).val = _
      rw [i.app_map]
      change (T.pp.map (F.map r) (i x)).val = _
      rw [PP.Track.val_map, lo, PP.Mark.bot_apply, sup_bot_eq]
      rfl
    pre := by
      intro X Y r x
      change (i ((e.chamber _ _).pre (F.map r) x)).val = _
      rw [i.app_pre]
      change (T.pp.pre (F.map r) (i x)).val = _
      rw [PP.Track.val_pre, g.hi]
      rfl
    rank := by
      intro X x
      change _ = (e.chamber _ _).len x
      rw [← i.len_app, PP.Track.rankPP_len, PP.Track.length_val, lo,
        PP.Mark.bot_apply, RawPP.Length.bot, sub_zero]
      rfl }⟩

theorem chamber_lines [RankQuotients.{0}] [EvalRank] [RedSpTensor] [ChamberGrade]
    {R : Arith} {v : Place R} (e : v.Eval) (s : Specialization v) [s.Good]
    {F : TFun C R.B} (f : S.Emb (R.wireOver F)) :
    Lines (chamber e s f) where
  good d := chamber_good e s f d
  seam := chamber_seam e s f

end WinRead
end OAI.NumberTheory.Langlands.FundamentalCurve
