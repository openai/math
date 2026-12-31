module

public import OAI.NumberTheory.Langlands.WireSys.SubRightAct.Drifts
public import OAI.NumberTheory.Langlands.WireSys.Sub.Across

/-!
# Compatible action lifts

Lifts of compatible actions intertwine (via the canonical based comparison).
Here we only require agreement of the action of one element with the action
of another element, on the smaller system. This handles in particular
relations via transition projections (also skew projections, using the whole
time group).
-/

public section

namespace OAI.NumberTheory.Langlands.WireSys.SubRightAct.Drifts

open ArithmeticIntersections Arith _root_.OAI.NumberTheory.Langlands.WireSys.Sub

variable [BasedUniqueAPI] {R S : Arith} [R.NeutralTensor] [S.NeutralTensor]
  {G G' : Type*} [Group G] [Group G']
  {D : R.wires.SubRightAct (TimeGroup G)} {H : D.sub.sys.ArithModel}
  {r : TimeGroup G → BasedTMap H.F H.F}
  {c : Bool}

theorem intertwine_incl
    {D' : R.wires.SubRightAct (TimeGroup G')} {K : D'.sub.sys.ArithModel}
    {t : TimeGroup G' → BasedTMap K.F K.F}
    (v : D.sub.Describes c H) (a : D.Drifts H r) (b : D'.Drifts K t)
    {h : D.sub ≤ D'.sub} {m} (hm : LiftIncl H K h m)
    {z : TimeGroup G} {u : TimeGroup G'}
    (e : ∀ ⦃X⦄ ⦃p : R.wires.pred X⦄, D.sub.mem p → D.eval z p = D'.eval u p) :
    Nonempty (((r z).seq m.toBasedTMap).Iso (m.toBasedTMap.seq (t u))) := by
  refine v.intertwine (a.scaled z) (b.scaled u) hm.scaled ?_
  intro X p
  apply D'.sub.incl.injective
  rw [← D'.eval_incl]
  change D.sub.incl (D.action.act z p) = D'.eval u (D.sub.incl p)
  rw [← D.eval_incl, e (D.sub.incl_mem p)]

theorem intertwine_across
    {D' : S.wires.SubRightAct (TimeGroup G')} {K : D'.sub.sys.ArithModel}
    {t : TimeGroup G' → BasedTMap K.F K.F}
    (v : D.sub.Describes c H) (a : D.Drifts H r) (b : D'.Drifts K t)
    {n : Map R S} {s : n.Strong} {f : s.wireEmb.Maps D.sub D'.sub}
    {l} (hl : LiftAcross s H K f l)
    {z : TimeGroup G} {u : TimeGroup G'}
    (e : ∀ ⦃X⦄ ⦃p : R.wires.pred X⦄, D.sub.mem p →
      D'.eval u (s.wireEmb p) = s.wireEmb (D.eval z p)) :
    Nonempty (((r z).seq l.toBasedTMap).Iso
      (l.toBasedTMap.seq ((t u).restrict s.neutral))) := by
  refine v.intertwine (a.scaled z) ((b.scaled u).onWires s.neutral) hl.scaled ?_
  intro X p
  change (s.wireEmb.restrictSub f) (D.action.act z p) =
    D'.action.act u ((s.wireEmb.restrictSub f) p)
  apply D'.sub.incl.injective
  rw [← D'.eval_incl, s.wireEmb.incl_restrictSub_app,
    s.wireEmb.incl_restrictSub_app, e (D.sub.incl_mem p), D.eval_incl]

end OAI.NumberTheory.Langlands.WireSys.SubRightAct.Drifts
