module

public import OAI.NumberTheory.Langlands.LatticeModifications.Needle.Swap
public import OAI.NumberTheory.Langlands.LatticeModifications.Dust.ChartBasic

/-!
# Reporting pins through the ordinary window quotient
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Needle

open scoped Ac
open Dust


variable {K N : Ac.{0}} [Tensor K] [Tensor N] {G : TFun K N}
    {X : K} {Y : N}

open TFun

structure Reports (G : TFun K N) (p : Mor (G X) Y) (x : Pin X) (y : Pin Y)
    (f : Mor (G x.carrier) y.carrier) : Prop where
  emits : G.Matches f (G.pairWire (G.bipWire p p) f) x.emit y.emit
  mask : G.Matches f f x.e y.e

lemma reports {m : Mill K Badge} (k : Key m) (g : Chart m G) (A j) :
    Reports G (g.π j) (k.pin A j) ((k.cast g).pin A j) (aid _) :=
  ⟨g.turn A j, Matches.on_map ..⟩

variable {p : Mor (G X) Y} {x : Pin X} {y : Pin Y} {f : Mor (G x.carrier) y.carrier}

lemma Reports.pad (h : Reports G p x y f)
    {A : K} {B : N} (z : Mor (G A) B) :
    Reports G p (x.pad A) (y.pad B) (G.pairWire f z) :=
  ⟨(h.emits.wr z).seq (Matches.assoc ..), h.mask.wr z⟩

lemma Reports.sharp (h : Reports G p x y f) (i : f.IsIso) (s : x.Sharp) : y.Sharp := by
  have l := h.emits.seq ((Matches.fst G p p).wr f)
  have r := h.emits.seq ((Matches.snd G p p).wr f)
  exact ⟨(h.mask.seq l).unique (l.seq (h.mask.wl p)) i s.stay,
    (r.seq (h.mask.wl p)).unique r i s.hit⟩

lemma Reports.moves (h : Reports G p x y f)
    {x' : Pin X} {y' : Pin Y} {f' : Mor (G x'.carrier) y'.carrier}
    (h' : Reports G p x' y' f') (i : f.IsIso)
    {a : Mor x.carrier x'.carrier} {a' : Mor y.carrier y'.carrier}
    (m : G.Matches f f' a a') (k : x.Moves x' a) : y.Moves y' a' :=
  ⟨(m.seq h'.emits).unique (h.emits.seq (m.wl _)) i k.emit,
    (h.mask.seq m).unique (m.seq h'.mask) i k.e⟩

variable {m : Mill K Badge} {k : Key m} {F : Badges}

private lemma matches_mul (A B C) (g : Chart m G) :
    G.Matches (G.pairWire (aid _) (aid _)) (aid _)
      (m.r.book.mul A B C) (g.mill.r.book.mul A B C) := by
  change G.map _ ≫ₐ aid _ = ((G.mul ..).inv ≫ₐ aid _ ⊗ₐ aid _) ≫ₐ (G.mul ..).hom ≫ₐ _
  simp

lemma cast_good (g : Chart m G) (h : k.Good F) : (k.cast g).Good F where
  sharp s a := (reports k g _ _).sharp (.aid _) (h.sharp s a)
  move {A B C j} c s a := by
    refine ((reports k g A j).pad (aid _)).moves (reports k g C j) ?_
      (matches_mul A B C g) (h.move c s a)
    unfold pairWire; erw [tMap_aid,Mor.seq_aid]; exact IsoA.inv_isIso _

private lemma cast_valid (g : Chart m G) (h : k.Good F) (b : g.book.Valid F)
    (mv : m.Valid F) : g.mill.Valid F := by
  have s := mv.rotor.strong
  refine ⟨b,⟨s.toValid.map G,fun c a =>
    (G.mul ..).hom_isIso.seq (G.map_isIso (s.mul_iso c a))⟩,?_⟩
  intro A B C j c s a
  exact ((cast_good g h).move c s a).emit.trans (Mor.seq_assoc ..)

lemma served {w : Swap m} {k : Key w.issue} (h : k.Good F)
    (mv : w.issue.Valid F) {g : Chart m G} (gv : g.Valid F) :
    (w.serve g).Quotient F ∧ (w.serve g).mill.Valid F ∧ (k.cast (w.serve g)).Good F := by
  have q := gv.quotient
  exact ⟨⟨q.split,q.empty,q.mul⟩, cast_valid _ h gv.signed.book mv,cast_good _ h⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Needle
