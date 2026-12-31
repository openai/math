module
public import OAI.NumberTheory.Langlands.ActionA.ModData
public import OAI.NumberTheory.Langlands.ActionA.Move
import OAI.NumberTheory.Langlands.AcBasic

/-! # Successive strengthening of module compatibility data -/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Windrow
open scoped Ac

variable {A C D : Ac.{0}} [Tensor A]
    (s : ActionA C A) (t : ActionA D A)
    (f : AF C D)

/-- Natural in venue objects. -/
structure Dross where
  app (x a) : IsoA (t (f x) a) (f (s x a))
  nat {x y} (u : Mor x y) (a) :
    t.map (f.map u) (aid a) ≫ₐ (app y a).hom =
      (app x a).hom ≫ₐ f.map (s.map u (aid a))

variable {s t f} (w : Dross s t f)

structure Dross.Laws (x : C) : Prop where
  spectator {a b} (u : Mor a b) :
    t.map (aid _) u ≫ₐ (w.app x b).hom =
      (w.app x a).hom ≫ₐ f.map (s.map (aid _) u)
  assoc (a b) :
    t.map (w.app x a).hom (aid b) ≫ₐ (w.app _ _).hom ≫ₐ f.map (s.assoc x a b).hom =
      (t.assoc _ _ _).hom ≫ₐ (w.app _ _).hom
  unit :
    (w.app x _).hom ≫ₐ f.map (s.unit x).hom = (t.unit _).hom

def Dross.modData (h : ∀ x, w.Laws x) : s.ModData t f where
  move := w.app
  natural {x y a b} u v := by
    have e : t.map (f.map u) v = t.map (f.map u) (aid a) ≫ₐ t.map (aid _) v := by
      rw [← t.map_seq,Mor.aid_seq,Mor.seq_aid]
    rw [e,Mor.seq_assoc,(h y).spectator,← Mor.seq_assoc,w.nat,Mor.seq_assoc,
      ← f.map_seq, ← s.map_seq,Mor.aid_seq,Mor.seq_aid]
  assoc x := (h x).assoc
  unit x := (h x).unit

def fromMove (m : s.Move t f) : Dross s t f :=
  ⟨m.app,fun u a => m.natural u (aid a)⟩

def fromMod (m : s.ModData t f) : Dross s t f :=
  ⟨m.move,fun u a => m.natural u (aid a)⟩

lemma fromMod_laws (m : s.ModData t f) (x : C) : (fromMod m).Laws x :=
  ⟨fun u => by simpa only [AF.map_aid, fromMod] using m.natural (aid x) u,
    m.assoc x, m.unit x⟩

lemma of_assoc (h : s.Coherent) (k : t.Coherent) (m : s.Move t f) (x : C)
    (cross : ∀ a b, t.map (m.app x a).hom (aid b) ≫ₐ (m.app _ _).hom ≫ₐ
      f.map (s.assoc x a b).hom = (t.assoc _ _ _).hom ≫ₐ (m.app _ _).hom) :
    (fromMove m).Laws x := by
  let w := fromMove m
  have spec {a b} (u : Mor a b) :
      t.map (aid _) u ≫ₐ (w.app x b).hom =
        (w.app x a).hom ≫ₐ f.map (s.map (aid _) u) := by
    rw [← f.map_aid x]
    exact m.natural (aid x) u
  refine ⟨spec,cross,?_⟩
  let a := tUnit A
  have c : t.map (w.app x a).hom (aid a) ≫ₐ (w.app _ _).hom ≫ₐ
      f.map (s.assoc x a a).hom = (t.assoc _ _ _).hom ≫ₐ (w.app _ _).hom := cross a a
  have e : t.map ((w.app x a).hom ≫ₐ f.map (s.unit x).hom) (aid a) =
      t.map (t.unit (f x)).hom (aid a) := by
    apply (w.app x a).hom_isIso.cancel_right.mp
    conv =>
      lhs
      rw [← Mor.seq_aid (aid a), t.map_seq, Mor.seq_assoc,w.nat,← h.triangle,f.map_seq,
        ← Mor.seq_assoc (w.app _ _).hom,← Mor.seq_assoc,c,Mor.seq_assoc,
        ← spec, ← Mor.seq_assoc,k.triangle]
  apply (t.unit _).hom_isIso.cancel_left.mp
  rw [← t.unit_nat, ← t.unit_nat,e]

variable {w} {z : Dross s t f} {J : Type} {x : J → C}

lemma Dross.Laws.like (e : ∀ j a, w.app (x j) a = z.app (x j) a)
    (j) (near : ∀ a, ∃ k, Nonempty (IsoA (x k) (s (x j) a)))
    (h : z.Laws (x j)) : w.Laws (x j) where
  spectator u := by rw [e,e,h.spectator]
  unit := by rw [e,h.unit]
  assoc a b := by
    obtain ⟨k,⟨i⟩⟩ := near a
    suffices n : (w.app (s (x j) a) b).hom = (z.app (s (x j) a) b).hom by
      rw [n,e,e,h.assoc]
    have c : (t.map (f.map i.hom) (aid b)).IsIso :=
      (t.right b).map_isIso (f.map_isIso i.hom_isIso)
    exact c.cancel_left.mp (by rw [w.nat,z.nat,e])

end OAI.NumberTheory.Langlands.LatticeModifications.Windrow
