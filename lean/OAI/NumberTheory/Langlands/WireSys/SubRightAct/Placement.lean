module

public import OAI.NumberTheory.Langlands.WireSys.SubRightAct.Dynamics
public import OAI.NumberTheory.Langlands.RecordGauge
public import OAI.NumberTheory.Langlands.WireSys.SubRightAct.ScalesDegree.Translate
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedSeq

/-! A horizontal placement at an orientation. -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys.SubRightAct

open ArithmeticIntersections Arith

variable {R : Arith} [R.NeutralTensor] {G : Type} [Group G] [TopologicalSpace G]
    (D : R.wires.SubRightAct (TimeGroup G))

local notation "H" => D.sub.horiz false

structure Placement (z : TimeGroup G) (i : TMap (H).R R) : Prop where
  rank (X) : R.rank (i.g X) = (H).R.rank X
  deg (X) : R.deg (i.c X) = z.scale * (H).R.deg X
  record {X} {p q : R.wires.pred X} {N} : D.DRecord p q N →
    OverlapRecord (R.ofN X) (D.eval z p) (D.eval z q) (i.c N)

variable {D} (h : D.WspLaws)
include h

theorem placement_one : D.Placement 1 D.realization.toTMap where
  rank := (H).realize.rank_eq
  deg X := by simpa using! (H).realize.deg_eq X
  record r := by rw [D.eval_one r.pl, D.eval_one r.ql]; exact r.realize h

variable [BasedLiftAPI false] [BasedUniqueAPI] [BasedTestAPI]
    (s : D.ScalesDegree) (v : (D.sub.horiz false).Valid false)
include s v

theorem placement (z) : D.Placement z
    ((D.translate false z).toTMap.seq D.realization.toTMap) where
  rank _ := ((H).realize.rank_eq _).trans (s.translate_rank v z _)
  deg _ := ((H).realize.deg_eq _).trans (s.translate_deg v z _)
  record {X p q N} r := by
    have eq {a : R.wires.pred X} (ha : D.sub.mem a) :
        (H).realize.cut ((D.translate false z).cut (D.descend a)) = D.eval z a := by
      obtain ⟨b, e⟩ := v.full (D.descend a)
      have eb : D.sub.incl b = a := (v.realize_cut b).symm.trans (by rw [e, h.descend_spec ha])
      rw [← e, s.translate_lifts v z b, v.realize_cut, ← eb, D.eval_incl]
      rfl
    rw [← eq r.pl, ← eq r.ql]
    exact (r.record.map (D.translate false z).toBasedAddMap).map (H).realize.toBasedAddMap

end OAI.NumberTheory.Langlands.WireSys.SubRightAct
