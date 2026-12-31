module

public import OAI.NumberTheory.Langlands.ArithSSQ

/-! # Squares on isomorphisms -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Sq

open scoped Ac

variable {C : Ac} [Abel C] {X X' Y Y' X'' Y'' : C}

structure IsoSquare (q : Sq X Y) (r : Sq X' Y') (e : IsoA X X') (j : IsoA Y Y') : Prop where
  hom : q.Square r e.hom j.hom
  inv : r.Square q e.inv j.inv

variable {q : Sq X Y} {r : Sq X' Y'} {e : IsoA X X'} {j : IsoA Y Y'}

lemma isoSquare_refl (q : Sq X Y) : q.IsoSquare q (.refl X) (.refl Y) :=
  ⟨q.square_aid, q.square_aid⟩

lemma exists_isoSquare_of_carries (h : q.Carries r e.hom) (k : r.Carries q e.inv) :
    ∃ j, q.IsoSquare r e j := by
  obtain ⟨a,ha⟩ := h.exists_square
  obtain ⟨b,hb⟩ := k.exists_square
  refine ⟨⟨a,b,?_,?_⟩,ha,hb⟩
  · exact (ha.seq hb).unique (by rw [e.hom_inv]; exact q.square_aid)
  · exact (hb.seq ha).unique (by rw [e.inv_hom]; exact r.square_aid)

namespace IsoSquare

lemma symm (h : q.IsoSquare r e j) : r.IsoSquare q e.symm j.symm :=
  ⟨h.inv,h.hom⟩

lemma trans {s : Sq X'' Y''} {e' : IsoA X' X''} {j' : IsoA Y' Y''}
    (h : q.IsoSquare r e j) (k : r.IsoSquare s e' j') :
    q.IsoSquare s (e.trans e') (j.trans j') :=
  ⟨h.hom.seq k.hom, k.inv.seq h.inv⟩

lemma push_pull (h : q.IsoSquare r e j) (U : Sb Y) :
    e.hom.push (q.pull U) = r.pull (j.hom.push U) :=
  h.hom.push_pull_iso h.inv U

lemma hi (h : q.IsoSquare r e j) : e.hom.push q.hi = r.hi := by
  rw [← Sq.pull_top, h.push_pull, Mor.push_top, j.hom_epic.range, Sq.pull_top]

lemma lo (h : q.IsoSquare r e j) : e.hom.push q.lo = r.lo := by
  rw [← Sq.pull_bot, h.push_pull, Mor.push_bot, Sq.pull_bot]

end IsoSquare

end OAI.NumberTheory.Langlands.Sq

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SSQ

open scoped Ac

variable {R : Arith} {X Y X' Y' : R.Bundle} {q : SSQ X Y} {r : SSQ X' Y'}

lemma _root_.OAI.NumberTheory.Langlands.Sq.IsoSquare.gen {e j} (h : q.obj.IsoSquare r.obj e j) :
    q.gen.IsoSquare r.gen (X.mapIso X' e) (Y.mapIso Y' j) :=
  ⟨h.hom.gen,h.inv.gen⟩

lemma exists_isoSquare (e : IsoA X.obj X'.obj)
    (hh : (X.map X' e.hom).push q.gen.hi = r.gen.hi)
    (hl : (X.map X' e.hom).push q.gen.lo = r.gen.lo) :
    ∃ j, q.obj.IsoSquare r.obj e j := by
  apply Sq.exists_isoSquare_of_carries
  · exact Sq.Carries.obj ⟨hl.le,hh.le⟩
  · apply Sq.Carries.obj
    constructor
    · rw [← hl, ← Mor.seq_push, Bundle.map_seq_map, e.hom_inv, X.map_aid, Mor.aid_push]
    · rw [← hh, ← Mor.seq_push, Bundle.map_seq_map, e.hom_inv, X.map_aid, Mor.aid_push]

variable (q)

/-- View the presentation inside a larger bundle. -/
def inside (X' : R.Bundle) (f : Mor X.obj X'.obj) (hf : f.SatMono) : SSQ X' Y :=
  ⟨q.M, q.i ≫ₐ f, q.p, q.sat.seq hf, q.epic⟩

lemma inside_square {f : Mor X.obj X'.obj} (hf : f.SatMono) :
    q.obj.Square (q.inside X' f hf).obj f (aid _) :=
  Sq.square_span (aid _) (by simp [inside]) (by simp [inside])

lemma inside_pull {f : Mor X.obj X'.obj} (hf : f.SatMono) (u : Y.Cut) :
    (q.inside X' f hf).gen.pull u = (X.map X' f).push (q.gen.pull u) := by
  rw [gen_pull, gen_pull]
  simp only [inside, ← Mor.seq_push, Bundle.map_seq_map]

/-- Change the presenting bundle by isomorphism. -/
def via (X' : R.Bundle) (e : IsoA X'.obj X.obj) : SSQ X' Y :=
  q.inside X' e.inv e.inv_isIso.satMono

lemma via_iso (X' : R.Bundle) (e : IsoA X'.obj X.obj) :
    (q.via X' e).obj.IsoSquare q.obj e (.refl _) := by
  refine ⟨Sq.square_span (aid _) ?_ ?_, q.inside_square _⟩ <;>
    simp [via, inside, Mor.seq_assoc]

lemma via_pull (X' : R.Bundle) (e : IsoA X'.obj X.obj) (u : Y.Cut) :
    (q.via X' e).gen.pull u = (X'.map X e.hom).pull (q.gen.pull u) := by
  rw [via, inside_pull]
  exact ((X'.mapIso X e).symm.push_eq_pull _)

variable {q}

lemma _root_.OAI.NumberTheory.Langlands.Sq.Square.via {f g} (h : q.obj.Square r.obj f g)
    {Z Z' : R.Bundle} {e : IsoA Z.obj X.obj} {e' : IsoA Z'.obj X'.obj}
    {k} (hk : k ≫ₐ e'.hom = e.hom ≫ₐ f) :
    (q.via Z e).obj.Square (r.via Z' e').obj k g := by
  have hs := ((q.via_iso Z e).hom.seq h).seq (r.via_iso Z' e').inv
  rw [← hk, Mor.seq_assoc, e'.hom_inv, Mor.seq_aid] at hs
  simpa using hs

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SSQ
