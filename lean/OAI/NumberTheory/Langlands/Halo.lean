module

public import OAI.NumberTheory.Langlands.DG.Booth

/-!
# Through-display conditions on a cast of actors

For each seed-vertex x and actor a, choose a proxy y, also a seed vertex,
and a display-side iso x·a ≅ y. We ask that edges, actor arrows
and associativity/unit lift through the display using these proxies.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands
open scoped Ac

namespace AF
variable {C D : Ac} (i : AF C D) {x y z : C} {a b c : D}

/-- A display arrow lifts. -/
def Thread (p : IsoA a (i x)) (q : IsoA b (i y)) (f : Mor a b) : Prop :=
  ∃ u, f ≫ₐ q.hom = p.hom ≫ₐ i.map u

/-- Two lifts are isomorphic. -/
def Near (p : IsoA a (i x)) (q : IsoA a (i y)) : Prop :=
  ∃ u : IsoA x y, p.hom ≫ₐ i.map u.hom = q.hom

variable {i} {p : IsoA a (i x)} {q : IsoA b (i y)} {r : IsoA c (i z)}

lemma Thread.seq {f : Mor a b} {g : Mor b c}
    (h : i.Thread p q f) (k : i.Thread q r g) :
    i.Thread p r (f ≫ₐ g) := by
  obtain ⟨u,h⟩ := h
  obtain ⟨v,k⟩ := k
  exact ⟨u ≫ₐ v, by rw [Mor.seq_assoc,k,← Mor.seq_assoc,h,Mor.seq_assoc,map_seq]⟩

lemma Near.refl (i : AF C D) (p : IsoA a (i x)) : i.Near p p :=
  ⟨.refl _, by simp⟩

namespace Near
variable {s : IsoA a (i y)} (h : i.Near p s)
include h

lemma symm : i.Near s p := by
  obtain ⟨u,h⟩ := h
  exact ⟨u.symm, by rw [← h,Mor.seq_assoc,← map_seq]; simp⟩

lemma trans {t : IsoA a (i z)} (k : i.Near s t) : i.Near p t := by
  obtain ⟨u,h⟩ := h
  obtain ⟨v,k⟩ := k
  exact ⟨u.trans v, by rw [IsoA.trans_hom,map_seq,← Mor.seq_assoc,h,k]⟩

lemma pre (e : IsoA b a) : i.Near (e.trans p) (e.trans s) := by
  obtain ⟨u,h⟩ := h
  exact ⟨u,by rw [IsoA.trans_hom,Mor.seq_assoc,h]; rfl⟩

lemma link {f : AF C C} {g : AF D D} (l : i.Link i f g) :
    i.Near ((g.iso p).trans (l.cmp.app _))
      ((g.iso s).trans (l.cmp.app _)) := by
  obtain ⟨u,h⟩ := h
  refine ⟨f.iso u, ?_⟩
  have n := l.cmp.natural u.hom
  dsimp only [seq_map] at n
  change (g.map p.hom ≫ₐ _) ≫ₐ i.map (f.map _) = _
  rw [Mor.seq_assoc, ← n, ← Mor.seq_assoc, ← map_seq,h]; rfl

lemma thread : i.Thread p s (aid _) := by
  obtain ⟨u,h⟩ := h
  exact ⟨u.hom, by rw [Mor.aid_seq,h]⟩

end Near

lemma Thread.near {x' y'} {s : IsoA a (i x')} {t : IsoA b (i y')} {f : Mor a b}
    (h : i.Thread p q f) (l : i.Near s p) (r : i.Near t q) :
    i.Thread s t f := by
  simpa only [Mor.seq_aid, Mor.aid_seq] using l.thread.seq (h.seq r.symm.thread)

end AF

namespace DG
variable {C D : DGCat.{0}} [Stable C] [Stable D] {Q : Graph}
  (X : Q.Rep C.Obj) (i : AF C.triCat.ac D.triCat.ac)
  {A : Ac.{0}} [Tensor A]

/-- Proposed proxy-seat lifts. -/
structure Halo (T : Orch D.triCat.ac A) where
  proxy : Q.Obj → A → Q.Obj
  via (x) (a) : IsoA (T.obj a (i (X.seat x))) (i (X.seat (proxy x a)))

namespace Halo
variable {X i} {T : Orch D.triCat.ac A} (w : Halo X i T)

def twice (x) (a b) :
    IsoA (T.obj b (T.obj a (i (X.seat x)))) (i (X.seat (w.proxy (w.proxy x a) b))) :=
  ((T.obj b).iso (w.via x a)).trans (w.via _ _)

structure Good : Prop where
  edge {x y} (e : Q.edge x y) (a) :
    i.Thread (w.via x a) (w.via y a) ((T.obj a).map (i.map (X.speak e)))
  map (x) {a b} (f : Mor a b) :
    i.Thread (w.via x a) (w.via x b) ((T.map f).app _)
  assoc (x) (a b) :
    i.Thread (w.twice x a b) (w.via x _) ((T.assoc a b).app _).hom
  unit (x) :
    i.Thread (w.via x _) (.refl _) (T.unit.app _).hom

end Halo

variable {X i} {I : OverAF i}
  {t : Concert D A}
  (w : Halo X i t.data)

namespace Booth.Cast
variable (c : Booth.Cast t I)

def Plays : Prop :=
  ∀ x a, i.Near ((c.matchUp a).link.cmp.app (X.seat x)) (w.via x a)

variable {c w} (h : c.Plays w)
include h

lemma near_twice (x) (a b) :
    i.Near (((c.matchUp a).link.seq (c.matchUp b).link).cmp.app (X.seat x))
      (w.twice x a b) := by
  exact ((h x a).link (c.matchUp b).link).trans ((h _ b).pre _)

lemma works (g : w.Good) {P} (m : ∀ a, P (c.actor a).enh) : Works c X P where
  mem := m
  map f x := by
    have w := g.map x f
    exact w.near (h ..) (h ..)
  assoc a b x := (g.assoc x a b).near (near_twice h ..) (h ..)
  unit x := (g.unit x).near (h ..) (.refl ..)

end Booth.Cast
end DG
end OAI.NumberTheory.Langlands
