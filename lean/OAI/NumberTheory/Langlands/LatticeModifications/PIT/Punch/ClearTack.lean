module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Gust

/-! # Switching with kites in a clear viewer -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Punch

open scoped Ac
open _root_.CategoryTheory DG

variable {I D ι T : Type} [AddCommGroup D] [SmallCategory T] {M : Machine I}
    [Serre.Available.{0}] {B : Playbill M D ι} {G : Graph} (X : Punch B G T)
    (v : Viewer M) {a b : Stamp M} (w : Kite M a b)

abbrev view (a : Stamp M) :=
  ((X.abacus a).roll {B with reader := v.reader B.edict.st.U}).pre X.seeds

structure Loft : Prop extends X.Tacks v w where
  setup : B.Setup
  ruler : X.ruler.Runs B.edict
  glass : v.ClearGlass
  bounded {x : X.Dot} : x.Live → v.Bounded B.edict.st (x.atBatch a.batch)

variable {X v w} {x y : X.Dot}

namespace Dot

variable (x : X.Dot)

def panel (d : Batch M.N) : Sheet M.N D :=
  {box := x.atBatch d, tag := x.body.tag}

variable {c d : Batch M.N}

abbrev high (v : Viewer M) (d) := v.Bounded B.edict.st (x.atBatch d)

theorem high_iso (h : x.high v c) (e : IsoA (x.mast v c) (x.mast v d)) :
    x.high v d := Fog.Finite.iso h e

abbrev looks (v : Viewer M) (d) :=
  (v.reader B.edict.st.U).obj (x.panel d)

variable (g : v.ClearGlass)

abbrev beams (h : x.high v d) : IsoA (x.mast v d) (g.af _ (x.looks v d)) :=
  g.iso B.edict.st (x.panel d) h


def glance (v : Viewer M) (f : Tape M c d) :
    Mor (x.looks v c) (x.looks v d) :=
  (v.reader B.edict.st.U).map (x.panel c) (x.panel d)
    (fun i _ => (x.leg f).val i)

theorem glance_beams (p : x.high v c) (q : x.high v d) (f : Tape M c d) :
    (x.leg f).airMap _ _ ≫ₐ (x.beams g q).hom =
      (x.beams g p).hom ≫ₐ (g.af _).map (x.glance v f) :=
  g.natural (p := x.panel c) (q := x.panel d) B.edict.st p q
    (fun i _ => (x.leg f).val i)

include g in
theorem glance_iso (p : x.high v c) (q : x.high v d) {f : Tape M c d}
    (h : (x.leg f).Neutral B.edict.st v.lamp) :
    (x.glance v f).IsIso := by
  apply (g.path.beam_faithful _).of_map_isIso
  have z := x.glance_beams g p q f
  rw [← (x.beams g p).inv_epic.cancel] at z
  simp at z
  change ((g.af _).map (x.glance v f)).IsIso
  rw [← z]
  exact (x.beams g p).inv_isIso.seq (((Tape.neutral_iff_air ..).mp h).seq (x.beams g q).hom_isIso)

end Dot

def Edge.above (v : Viewer M) (e : X.Edge x y) (d) :
    Mor (x.looks v d) (y.looks v d) :=
  (v.reader B.edict.st.U).map _ _ (e.atBatch d)


theorem Edge.beams (g : v.ClearGlass) (e : X.Edge x y) {d}
    (p : x.high v d) (q : y.high v d) :
    v.airMap _ (e.atBatch d) ≫ₐ (y.beams g q).hom =
      (x.beams g p).hom ≫ₐ (g.af _).map (e.above v d) :=
  g.natural (p := x.panel d) (q := y.panel d) B.edict.st p q _

theorem Edge.glance (g : v.ClearGlass) (s : B.Setup) (h : X.ruler.Runs B.edict)
    (e : X.Edge x y) {c d} {f : Tape M c d}
    (p : x.high v c) (q : y.high v c) (r : x.high v d) (t : y.high v d)
    (u : f.Uses B.edict.st.U B.outer) :
    e.above v c ≫ₐ y.glance v f = x.glance v f ≫ₐ e.above v d := by
  have z := congrArg (· ≫ₐ (y.beams g t).hom) (e.gust v s h u)
  rw [Mor.seq_assoc,y.glance_beams g q t,← Mor.seq_assoc,e.beams g p q] at z
  rw [Mor.seq_assoc (Tape.airMap ..),e.beams g r t,← Mor.seq_assoc (Tape.airMap ..),
    x.glance_beams g p r] at z
  rw [Mor.seq_assoc,Mor.seq_assoc,(x.beams g p).hom_epic.cancel] at z
  apply (g.path.beam_faithful _)
  rw [AF.map_seq,AF.map_seq]
  exact z


namespace Loft
variable (l : X.Loft v w)
include l

theorem start (hx : x.Live) : x.high v a.batch := l.bounded hx

theorem left (hx : x.Live) : x.high v w.left :=
  x.high_iso (l.start hx) (l.toTacks.string hx).la

theorem mid (hx : x.Live) : x.high v w.mid :=
  x.high_iso (l.left hx) (l.toTacks.string hx).lm.symm

theorem right (hx : x.Live) : x.high v w.right :=
  x.high_iso (l.mid hx) (l.toTacks.string hx).rm

theorem finish (hx : x.Live) : x.high v b.batch :=
  x.high_iso (l.start hx) (l.toTacks.iso hx)

/-- Every `hom` field is the reader arrow of the corresponding leg (`glance`). -/
def string (hx : x.Live) :
    Kite.String (x.looks v a.batch) (x.looks v b.batch) (x.looks v w.mid)
      (x.looks v w.left) (x.looks v w.right) :=
  ⟨(x.glance_iso l.glass (l.start hx) (l.left hx) (l.lifts hx).1).iso,
    (x.glance_iso l.glass (l.mid hx) (l.left hx) (l.lifts hx).2.1).iso,
    (x.glance_iso l.glass (l.finish hx) (l.right hx) (l.lifts hx).2.2.1).iso,
    (x.glance_iso l.glass (l.mid hx) (l.right hx) (l.lifts hx).2.2.2).iso⟩


theorem natural (e : X.Edge x y) (hx : x.Live) (hy : y.Live) :
    e.above v a.batch ≫ₐ (l.string hy).iso.hom =
    (l.string hx).iso.hom ≫ₐ e.above v b.batch :=
  (l.string hx).natural (l.string hy) (e.above v _) (e.above v _)
    (e.above v _) (e.above v _) (e.above v _)
    (e.glance l.glass l.setup l.ruler (l.start hx) (l.start hy)
      (l.left hx) (l.left hy) l.support.1)
    (e.glance l.glass l.setup l.ruler (l.mid hx) (l.mid hy)
      (l.left hx) (l.left hy) l.support.2.1)
    (e.glance l.glass l.setup l.ruler (l.finish hx) (l.finish hy)
      (l.right hx) (l.right hy) l.support.2.2.1)
    (e.glance l.glass l.setup l.ruler (l.mid hx) (l.mid hy)
      (l.right hx) (l.right hy) l.support.2.2.2)

omit l in
theorem live {i t} (h : (X.view v b).live i t) : Dot.Live (X := X) ⟨i,t⟩ :=
  Wire.l (b := b) h

/-- Viewer-roll isomorphism. At each dot exactly `(string _).iso`. -/
def matchRoll : (X.view v a).Match (X.view v b) where
  live {i t} h := (Dot.live_iff (X := X) ⟨i,t⟩ a).mpr (live h)
  iso _ _ h :=
    let j := (l.string (live h)).iso
    ⟨j.hom, j.inv, j.hom_inv, j.inv_hom⟩
  test i _ _ f h k := l.natural (.nav i f) (live h) (live k)
  edge e t h k := l.natural (.stroke e t) (live h) (live k)

end Loft
end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Punch

