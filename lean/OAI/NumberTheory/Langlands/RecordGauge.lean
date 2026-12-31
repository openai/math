module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SubSat
public import OAI.NumberTheory.Langlands.WireSys.SubRightAct.Wsp
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Record
public import OAI.NumberTheory.Langlands.FundamentalCurve.Gauge
public import OAI.NumberTheory.Langlands.FundamentalCurve.Gap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedEmb
import OAI.NumberTheory.Langlands.WireSys.Emb.Emb
import OAI.NumberTheory.Langlands.Collision
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.OnCuts

/-! Gauges from rational cut pairs; records and specialization. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open FundamentalCurve
open scoped Ac

namespace OverlapRecord

variable {R : Arith} {A : R.Bundle} {p q : A.Cut} {N : R.C}

theorem symm (h : OverlapRecord A p q N) : OverlapRecord A q p N :=
  ⟨h.right, h.left, by rw [sup_comm]; exact h.iso⟩

theorem of_push (hp : A.Rational p) (hq : A.Rational q) {T : R.C}
    {f : Mor A.obj T} (hf : f.Epic) (hk : f.ker = A.sat p) :
    OverlapRecord A p q (f.push (A.sat q)).quot :=
  ⟨hp, hq, ⟨(hf.seq (f.push (A.sat q)).proj_epic).iso (Sb.proj_epic _) (by
    rw [Sb.ker_proj, Mor.ker_seq, Sb.ker_proj, Mor.pull_push, hk, sup_comm])⟩⟩

/-- Quotient by the first denominator yields a gauge when the record is torsion. -/
theorem gauge (hp : A.Rational p) (hq : A.Rational q) (hpos : rk p < A.rank)
    (ht : p ⊔ q = ⊤) :
    ∃ g : Gauge R, g.B.rank = A.rank - rk p ∧ OverlapRecord A p q g.U.quot := by
  have h := of_push hp hq (A.sat p).proj_epic (Sb.ker_proj _)
  have hr : hp.quotBundle.rank = _ := hp.rank_quot
  exact ⟨⟨hp.quotBundle, _, hr.symm ▸ sub_pos.mpr hpos, h.isTorsion ht⟩, hr, h⟩

theorem gap (h : OverlapRecord A p q N) (x : Point R) :
    x.spGap A q p = A.rank - rk p - x N := by
  rw [x.spGap_formula h.right h.left, x.iso h.symm.iso.some]

/-- Transport records in both realizations and flow translations. -/
theorem map {C : Ac} {S : Arith} {F : AF C R.B} {G : AF C S.B}
    {X : C} {p q : (F.bundle X).Cut} (h : OverlapRecord (F.bundle X) p q N)
    (m : BasedAddMap F G) :
    OverlapRecord (G.bundle X) (m.cut p) (m.cut q) (m.c N) :=
  ⟨m.rational_cut h.left, m.rational_cut h.right, ⟨(m.c.iso h.iso.some).trans <|
    m.exactC.rightExact.collisionIso (m.ciso X).hom_isIso.epic
      (by rw [← m.sub_sat h.left, m.pull_sub]) (by rw [← m.sub_sat h.right, m.pull_sub])⟩⟩

end OverlapRecord

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

namespace OAI.NumberTheory.Langlands.WireSys.SubRightAct

open ArithmeticIntersections Arith FundamentalCurve

variable {R : Arith} [R.NeutralTensor] {G : Type} [Group G] [TopologicalSpace G]
    {D : R.wires.SubRightAct G} {X : R.N} {p q : R.wires.pred X}

local notation "H" => D.sub.horiz false

/-- Integral overlap record after horizontal descent. -/
structure DRecord (D : R.wires.SubRightAct G) {X : R.N} (p q : R.wires.pred X)
    (N : (D.sub.horiz false).R.C) : Prop where
  pl : D.sub.mem p
  ql : D.sub.mem q
  record : OverlapRecord ((D.sub.horiz false).bundle X) (D.descend p) (D.descend q) N

variable (h : D.WspLaws)
include h

theorem DRecord.realize {N} (r : D.DRecord p q N) :
    OverlapRecord (R.ofN X) p q ((H).realize.c N) := by
  have ha := r.record.map (H).realize.toBasedAddMap
  rw [h.descend_spec r.pl, h.descend_spec r.ql] at ha
  exact ha

theorem WspLaws.rk_descend (hp : D.sub.mem p) : rk (D.descend p) = rk p := by
  calc
    _ = rk ((H).realize.cut (D.descend p)) :=
      ((H).realize.rank_cut _ |>.trans ((H).realize.rank_eq _)).symm
    _ = _ := by rw [h.descend_spec hp]

omit h [TopologicalSpace G] in
theorem rank_horiz_bundle :
    ((H).bundle X).rank = (R.ofN X).rank :=
  ((H).realize.rank_eq _).symm.trans (R.rank_iso ((H).realize.giso X))

theorem DRecord.wsp_gap {N} (r : D.DRecord p q N) (x : D.Pt) :
    gap (D.wsp x q) (D.wsp x p) = (R.ofN X).rank - rk p - x N := by
  rw [h.wsp_gap x r.ql r.pl]
  refine (r.record.gap x.toPoint).trans ?_
  rw [h.rk_descend r.pl, rank_horiz_bundle]

theorem WspLaws.descend_gauge (pl : D.sub.mem p) (ql : D.sub.mem q)
    (hp : (R.ofN X).Rational p) (hq : (R.ofN X).Rational q)
    (hpos : rk p < (R.ofN X).rank) (ht : p ⊔ q = ⊤) :
    ∃ g : Gauge (H).R, g.B.rank = (R.ofN X).rank - rk p ∧ D.DRecord p q g.U.quot := by
  have htd : D.descend p ⊔ D.descend q = ⊤ := by
    apply (H).realize.emb.injective
    rw [(H).realize.emb.app_sup, (H).realize.emb.app_top, (H).realize.emb_app,
      (H).realize.emb_app, h.descend_spec pl, h.descend_spec ql]
    exact ht
  obtain ⟨g, hr, hg⟩ := OverlapRecord.gauge (h.descend_rat pl hp) (h.descend_rat ql hq)
    (by rw [h.rk_descend pl, rank_horiz_bundle]; exact hpos) htd
  exact ⟨g, by rw [hr, h.rk_descend pl, rank_horiz_bundle], pl, ql, hg⟩

end OAI.NumberTheory.Langlands.WireSys.SubRightAct
