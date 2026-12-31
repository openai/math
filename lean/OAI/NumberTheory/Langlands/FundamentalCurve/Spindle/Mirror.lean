module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.House
public import OAI.NumberTheory.Langlands.AFSq
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.Segment
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.FormPoleBasic

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.SegmentBasic

/-! Port graph and saturation comparisons for a valid house. -/

public section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle

open scoped Ac
open ArithmeticIntersections Arith

private lemma segment
    {L : Arith} {X Y X' Y' : L.G} {a : Form X} {b : Form Y} {q : Sq X Y}
    (h : a.Segment b q) (e : IsoA X X') (f : IsoA Y Y') {r : Sq X' Y'}
    (he : q.Square r e.hom f.hom) (hi : r.Square q e.inv f.inv) :
    (a.reframe e).Segment (b.reframe f) r := by
  have k : (Sq.epi e.hom e.hom_epic).seq r = q.seq (.epi f.hom f.hom_epic) := by
    apply Sq.ext
    intro x y
    simp only [Sq.seq_has, Sq.epi_has, exists_eq_left']
    constructor
    · intro h
      exact ⟨_, by simpa using hi h, f.inv_hom_apply y⟩
    · rintro ⟨z,h,rfl⟩
      exact he h
  apply (a.segment_reframe e).seq_iff.mp
  rw [k]
  exact h.seq (b.segment_reframe f)

private lemma sq_eq {C : Ac} [Abel C] {X Y : C} {q r : Sq X Y}
    (h : q.Square r (aid X) (aid Y)) (hi : r.Square q (aid X) (aid Y)) : q = r :=
  Sq.ext (fun _ _ => ⟨fun u => by simpa using h u, fun u => by simpa using hi u⟩)

variable {I : Type} {U : UFrame I} {R T L : Arith} {m : Map T L}
variable [Serre.Available.{0}]
variable {l : ALim U (fun _ => R) m} [R.NeutralTensor]
variable {H : Type} [Group H] {D : R.wires.SubRightAct (TimeGroup H)}
variable {v : Place R} {p : House l D v}

variable {X Y : Clear U R}

theorem amber_graph (f : Mor X Y) :
    (amber U R).sub f.graph = ((amber U R).map f).graph := by
  rw [← AF.sub_graph, amber_bip, IsoA.refl_hom, Mor.aid_push]

namespace House.Valid
variable (hp : p.Valid) (law : Law U D)
variable {a : Port D X} {b : Port D Y}

include hp
theorem total (ha : a.Valid) : a.d ⊤ = (p.form a).deg := by
  rw [← hp.degree _ ha, AF.sub_top, Form.d_top]

include law
theorem degree_pair (ha : a.Valid) (hb : b.Valid) (fee : a.c = b.c)
    (K : Sb (bip (amber U R X) (amber U R Y))) :
    ((p.form a).bip (p.form b)).d ((l.under.bipIso ..).hom.push (l.under.sub K)) =
      (a.plus b).d K := by
  rw [← hp.degree _ (law.plus ha hb fee), hp.plus a b ha hb fee,
      Form.d_reframe, IsoA.push_eq_pull]
  rfl

theorem graph_iff (ha : a.Valid) (hb : b.Valid) (fee : a.c = b.c)
    (f : Mor (amber U R X) (amber U R Y)) :
    a.d ⊤ ≤ (a.plus b).d f.graph ↔
      (p.form a).Integral (p.form b) (l.under.map f) := by
  rw [hp.total ha, ← hp.degree_pair law ha hb fee, AF.sub_graph, ← Form.d_graph_eq]
  exact ⟨fun h => Form.d_graph_le.antisymm h, (·.ge)⟩

theorem sat_iff (ha : a.Valid) (hb : b.Valid) (fee : a.c = b.c)
    (q : Sq X Y) :
    a.Sat b q ↔ (p.form a).Segment (p.form b)
      (l.under_exact.sq ((amber_exact U R).sq q)) := by
  rw [show ∀ r, (p.form a).Segment (p.form b) r ↔
    ((p.form a).bip (p.form b)).d r.rel = (p.form a).d r.hi ∧
    ((p.form a).bip (p.form b)).d r.rel = (p.form a).d r.lo + (p.form b).d ⊤ ∧
    ((p.form a).bip (p.form b)).d r.rel ≠ ⊥ from
    fun _ => ⟨fun h => ⟨h.left,h.right,h.rat⟩, fun h => ⟨h.2.2,h.1,h.2.1⟩⟩]
  simp only [AF.Exact.sq_rel, AF.Exact.sq_hi, AF.Exact.sq_lo, amber_bip]
  rw [hp.degree_pair law ha hb fee, hp.degree _ ha, hp.degree _ ha, Form.d_top,
    ← hp.total hb, IsoA.refl_hom, Mor.aid_push]
  rfl

theorem alike_iff {b : Port D X} (ha : a.Valid) (hb : b.Valid) (fee : a.c = b.c) :
    a.Alike b ↔ p.form a = p.form b := by
  rw [Port.Alike, hp.sat_iff law ha hb fee, AF.Exact.sq_refl, AF.Exact.sq_refl]
  constructor
  · intro h
    exact (Form.segment_refl _).unique h
  · intro h
    rw [h]
    exact Form.segment_refl _

theorem sat_pull (ha : a.Valid) (hb : b.Valid) (fee : a.c = b.c)
    {q} (hs : a.Sat b q) (K : Sb (amber U R Y)) :
    a.d (((amber_exact U R).sq q).pull K) =
      a.d ((amber U R).sub q.lo) + b.d K := by
  rw [hp.sat_iff law ha hb fee] at hs
  rw [← hp.degree _ ha, ← hp.degree _ ha ((amber U R).sub q.lo),
    ← hp.degree _ hb, l.under_exact.sub_sq_pull,
    ← (amber_exact U R).sq_lo, ← l.under_exact.sq_lo]
  exact hs.d_pull _

omit law in
theorem degree_eq {b : Port D X} (ha : a.Valid) (hb : b.Valid)
    (h : p.form a = p.form b) : a.d = b.d := by
  funext K
  rw [← hp.degree _ ha, ← hp.degree _ hb, h]

theorem sat_prod {X' Y' : Clear U R} {a' : Port D X'} {b' : Port D Y'}
    (ha : a.Valid) (hb : b.Valid) (ha' : a'.Valid) (hb' : b'.Valid)
    (fee : a.c = b.c) (fee' : a'.c = b'.c) (cross : a.c = a'.c)
    {q q'} (hs : a.Sat b q) (hs' : a'.Sat b' q') :
    (a.plus a').Sat (b.plus b') (q.prod q') := by
  rw [hp.sat_iff law ha hb fee] at hs
  rw [hp.sat_iff law ha' hb' fee'] at hs'
  have bc := fee.symm.trans (cross.trans fee')
  have h := (amber_exact U R).square_sq_prod_hom q q'
  have hi := (amber_exact U R).square_sq_prod_inv q q'
  simp only [amber_bip, IsoA.refl_hom, IsoA.refl_inv] at h hi
  have e :
      (amber_exact U R).sq (q.prod q') =
        ((amber_exact U R).sq q).prod ((amber_exact U R).sq q') :=
    sq_eq h hi
  rw [hp.sat_iff law (law.plus ha ha' cross) (law.plus hb hb' bc) fee,
    hp.plus _ _ ha ha' cross, hp.plus _ _ hb hb' bc, e]
  apply segment (hs.bip hs')
  · exact l.under_exact.square_sq_prod_inv _ _
  · exact l.under_exact.square_sq_prod_hom _ _

end House.Valid
end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
