module

public import OAI.NumberTheory.Langlands.SlotRecord
public import OAI.NumberTheory.Langlands.WireSys.SubRightAct.Wsp
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedEmb
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SubSat
import OAI.NumberTheory.Langlands.FundamentalCurve.HStage.JetSpectator
import OAI.NumberTheory.Langlands.FundamentalCurve.HStage.LiftArrows

/-!
# Slots witness the tangent overlap
-/

public section

namespace OAI.NumberTheory.Langlands

open ArithmeticIntersections FundamentalCurve
open scoped Ac

variable {R : Arith} [R.NeutralTensor] {P : PrimePlaces R} {r : ℝ} {t : Tape P r}
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
  {l : t.Label G} {w : ℝ} {A E : Profile G}

theorem FundamentalCurve.HStage.HasSlots.eval_sat {W : WireClass R} {S : HStage R W}
    (h : S.HasSlots l) (hl : l.HasSlots) (n : W.OK (t.T w))
    (ha : (S.slots l).OK w A) (hw : 0 ≤ w)
    {p} (hp : (S.F.bundle n.inN).Rational p)
    (he : S.realize.cut p = l.kernel w A) :
    (S.eval l w A n).ker = (S.F.bundle n.inN).sat p := by
  apply S.faithful.sub_injective
  rw [← (h.covers_eval ha hw n).pull_ker S.realize.exactC.leftExact,
    hl.valid.eval_ker (S.slotOK_ambient l ha) hw, ← S.realize.pull_sub, S.realize.sub_sat hp, he]
  rfl

namespace WireSys.SubRightAct.WspLaws

variable {D : R.wires.SubRightAct (TimeGroup G)}
  (h : D.WspLaws) (x : D.Pt)
  {X : R.N} {p q : R.wires.pred X}

local notation "S" => D.sub.stage false

include h

section
omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [CompactSpace G]

theorem rank_descend (hp : D.sub.mem p) :
    rk (D.descend p) = rk p :=
  ((S).realize.emb.rk_app (D.descend p)).symm.trans
    (congrArg rk (h.descend_spec hp))

theorem touch (hp : D.sub.mem p) (hq : D.sub.mem q)
    (rp : (R.ofN X).Rational p) (rq : (R.ofN X).Rational q) :
    x.toPoint (((S).F.bundle X).sat (D.descend p) ⊔
      ((S).F.bundle X).sat (D.descend q)).quot =
    (R.ofN X).rank - rk (D.wsp x p ⊔ D.wsp x q) := by
  have e := (h.wsp_gap x hp hq).trans
    (x.toPoint.spGap_formula (h.descend_rat hp rp) (h.descend_rat hq rq))
  have er : ((S).F.bundle X).rank = (R.ofN X).rank := by
    rw [Arith.Bundle.rank_eq_rk, Arith.Bundle.rank_eq_rk]; exact (S).rk_wire X
  rw [er, gap_eq, h.rank_descend hq, h.wsp_rank x hq] at e
  linarith only [e]

end

theorem slot_touch (hl : l.HasSlots) (hs : (S).HasSlots l)
    (n : WireClass.all.OK (t.T w)) (hw : 0 ≤ w)
    (ha : ((S).slots l).OK w A) (he : ((S).slots l).OK w E)
    (ma : D.sub.mem (X := n.inN) (l.kernel w A))
    (me : D.sub.mem (X := n.inN) (l.kernel w E))
    (ra : (t.T w).Rational (l.kernel w A))
    (re : (t.T w).Rational (l.kernel w E)) :
    x.toPoint (((S).eval l w A n).clash ((S).eval l w E n)) =
    (t.T w).rank -
      rk (D.wsp x (X := n.inN) (l.kernel w A) ⊔ D.wsp x (X := n.inN) (l.kernel w E)) := by
  rw [Mor.clash,
    hs.eval_sat hl n ha hw (h.descend_rat ma ra) (h.descend_spec ma),
    hs.eval_sat hl n he hw (h.descend_rat me re) (h.descend_spec me)]
  exact h.touch x ma me ra re

end WireSys.SubRightAct.WspLaws

end OAI.NumberTheory.Langlands
