module

public import OAI.NumberTheory.Langlands.FundamentalCurve.OrbitScene.Roving
public import OAI.NumberTheory.Langlands.FundamentalCurve.BeamScene
public import OAI.NumberTheory.Langlands.WireSys.SubRightAct.Translate
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralCut
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.NeutralSat
import OAI.NumberTheory.Langlands.Profile.Translate
import OAI.NumberTheory.Langlands.WireSys.Emb.Emb
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedEmb

/-! An overlap gauge of controlled cost from any separated braid. -/

public section
namespace OAI.NumberTheory.Langlands
open ArithmeticIntersections Arith FundamentalCurve

namespace WireSys.SubRightAct

variable {R : Arith} [R.NeutralTensor] {G : Type} [Group G] [TopologicalSpace G]
    {D : R.wires.SubRightAct (TimeGroup G)} {X} {p q : R.wires.pred X} {N : (D.sub.horiz false).R.C}

/-- Horizontal form of Placement.record. -/
lemma DRecord.translate (r : D.DRecord p q N) (h : D.WspLaws)
    (v : (D.sub.horiz false).Valid false) (t : D.TranslateLaw false) (z) :
    D.DRecord (D.eval z p) (D.eval z q) ((D.translate false z).c N) := by
  refine ⟨D.eval_mem z _, D.eval_mem z _, ?_⟩
  have eq {a : R.wires.pred X} (ha : D.sub.mem a) :
      (D.translate false z).cut (D.descend a) = D.descend (D.eval z a) := by
    have inj : Function.Injective ((D.sub.horiz false).realize.cut (X := X)) :=
      fun _ _ e => (D.sub.horiz false).realize.emb.injective e
    apply inj
    rw [h.descend_spec (D.eval_mem z _)]
    obtain ⟨b, e⟩ := v.full (D.descend a)
    have eb : D.sub.incl b = a := (v.realize_cut b).symm.trans (by rw [e, h.descend_spec ha])
    rw [← e, t.lifts z b, v.realize_cut, ← eb, D.eval_incl]
    rfl
  rw [← eq r.pl, ← eq r.ql]
  exact r.record.map _

-- cf. BlochKato.TP.Torch.ID.eval_clear
omit [TopologicalSpace G] in
private lemma eval_clear (z : TimeGroup G) (h : (R.ofN X).Clear p) : D.eval z p = p := by
  obtain ⟨U, rfl⟩ := (R.exists_sub_nGen_iff X p).mpr h
  have e : R.nGen.sub U = R.wires.map U.incl ⊤ := Mor.push_top _ |>.symm
  rw [e, ← D.sub.incl.app_top, ← D.sub.incl.app_map, D.eval_incl,
    (D.action.act z).app_map, (D.action.act z).app_top]

end WireSys.SubRightAct
open WireSys.SubRightAct

theorem ArithmeticIntersections.Arith.OverlapRecord.cost_clear {R : Arith} [Ambient R] {T : R.Bundle} {p q : T.Cut}
    {M} (r : OverlapRecord T p q M) (n : T.Neutral) (c : T.Clear q) :
    R.deg M ≤ R.deg (T.sat p).quot := by
  rw [R.deg_iso r.iso.some]
  have h := n.obj.nonpos (T.sat p ⊓ T.sat q)
  linarith only [h, (c.sat_neutral n).deg, R.deg_sup_add_deg_inf (T.sat p) (T.sat q),
    R.deg_exact (T.sat p ⊔ T.sat q).short, R.deg_exact (T.sat p).short]

namespace FundamentalCurve.BeamScene

variable {B : Base} [Ambient B.R] {G : Type} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] [BorelSpace G] [IsCompactLie G]
    {L : ℝ} {t : Tape B.P L}
    {l : t.Label G} {m : PrimeMotion B.P G}

theorem lamp (h : BeamScene l m) (wind : m.D.TranslateLaw false)
    (v : (m.horiz false).Valid false) {x : m.Pt} (hx : OrbitScene.Roving l m x)
    {w} {A C} (ha : Good l w A) (hc : Good l w C)
    (hp : 0 < A.mass)
    (sep : ∃ z, l.BraidOK w 0 (A.right z) C ∧ Disjoint (tsupport (A.right z)) (tsupport C))
    (n : (t.T w).Neutral) :
    ∃ g : Gauge m.H, g.B.rank = t.mult * A.mass ∧
      m.H.deg g.U.quot ≤ B.R.deg (K l w A).quot ∧
      ∀ z, m.D.DRecord (X := n.inN)
        (l.kernel w (A.right z)) (m.D.wsp x (l.kernel w C)) ((m.D.translate false z).c g.U.quot) := by
  let q := m.D.wsp x (X := n.inN) (l.kernel w C)
  have c : (t.T w).Clear q := h.spec.wsp_clear x (h.mem n hc.lt)
  have mq := h.spec.clear_mem (X := n.inN) c
  have mp := h.mem n ha.lt
  have rk' := h.rank ha.lt.le
  have ht : l.kernel w A ⊔ q = ⊤ := by
    obtain ⟨z,ok,d⟩ := sep
    have e := h.spec.wsp_gap_le (z • x) mq mp
    rw [h.spec.wsp_fixed _ c, h.spec.wsp_smul x z mp, h.action n ha.lt z,
      hx ok d (by simpa using hp) n, Profile.mass_right, gap_eq, rk'] at e
    rw [sup_comm]
    refine eq_of_le_of_rk_ge le_top ?_
    rw [Sb.rk_top]
    change (t.T w).rank ≤ _
    calc
      _ = t.mult * A.mass + ((t.T w).rank - t.mult * A.mass) := (add_sub_cancel ..).symm
      _ ≤ _ := le_sub_iff_add_le.mp e
  obtain ⟨g,hg,r⟩ := h.spec.descend_gauge mp mq (h.rat ha) c.asRat
    (rk'.trans_lt (sub_lt_self _ (mul_pos h.toOrbitScene.mult_pos hp))) ht
  refine ⟨g,hg.trans ?_, ?_, ?_⟩
  · rw [rk']
    exact sub_sub_cancel _ _
  · exact ((m.horiz false).realize.deg_eq _).symm.trans_le ((r.realize h.spec.toWspLaws).cost_clear n c)
  · intro z
    have p := r.translate h.spec.toWspLaws v wind z
    rwa [h.action n ha.lt z, eval_clear z c] at p

end FundamentalCurve.BeamScene
end OAI.NumberTheory.Langlands
