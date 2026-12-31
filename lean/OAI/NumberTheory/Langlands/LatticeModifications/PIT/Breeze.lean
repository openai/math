module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Gust

/-! # Kite leg criterion, including change of bracketing -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT
open Supply _root_.CategoryTheory DG

variable {I D ι T : Type} {M : Machine I} {s : Station I}

namespace Kite

variable (s) {a b : Stamp M} (w : Kite M a b)

def Blows (p : Lamps M) :=
  ∀ x c, Draftable s x c → a.Fits s c → b.Fits s c →
    w.Rig fun {u v} f => Swarm s x (u.mul c) ∧ Swarm s x (v.mul c) ∧ (f.wr c).Neutral s p

def Fords {p : Lamps M} (x : Qty) (P : Plate p) :=
  ∀ c, Draftable s x c → a.Fits s c → b.Fits s c →
    w.Rig fun f => (f.wr c).Sends s P P ∧ (f.wr c).Fills s P P

end Kite

def Plate.Weaves {p : Lamps M} (P : Plate p) (s : Station I) (x : Qty) :=
  ∀ ⦃a b : Batch M.N⦄, Swarm s x a → Swarm s x b → ∀ (d : Rib a b) m,
    (d.hom.tape m).Sends s P P ∧ (d.inv.tape m).Sends s P P

namespace Kite

variable {a b : Stamp M} (w : Kite M a b)

structure OpenSky (s : Station I) (p : Lamps M) (r : Region M) : Prop where
  support : w.Rig fun f => f.Uses s.U r
  blows : w.Blows s p

variable [AddCommGroup D]


structure Sepia (o : Office M D) (e : Edict M D ι) (r : Region M) : Prop
    extends w.OpenSky e.st o.lamp r where
  weaves {z : Entry I D} : e.head.Live z → ∀ k,
    (o.duo.cut z.yaw k).Weaves e.st z.width
  fords {z : Entry I D} : e.head.Live z → ∀ k,
    w.Fords e.st z.width (o.duo.cut z.yaw k)

end Kite

theorem Kite.Rig.map {a b : Stamp M} {w : Kite M a b}
    {P Q : ∀ {u v}, Tape M u v → Prop} (h : w.Rig (@P))
    (g : ∀ {u v} (f : Tape M u v), P f → Q f) : w.Rig (@Q) :=
  ⟨g _ h.1,g _ h.2.1,g _ h.2.2.1,g _ h.2.2.2⟩

variable [Serre.Available.{0}]

open scoped Ac
def Viewer.ribAir (v : Viewer M) (s : Station I) {a b : Batch M.N} (d : Rib a b) :
    IsoA (v.airObj s a) (v.airObj s b) where
  hom := v.airMap s d.hom
  inv := v.airMap s d.inv
  hom_inv := by rw [← Viewer.airMap_seq,Rib.hom_inv,Viewer.airMap_id]
  inv_hom := by rw [← Viewer.airMap_seq,Rib.inv_hom,Viewer.airMap_id]

namespace Punch.Dot

variable [AddCommGroup D] [SmallCategory T] {B : Playbill M D ι} {G : Graph}
    {X : Punch B G T} (x : X.Dot) (v : Viewer M)


abbrev endBatch (d : Batch M.N) := d.mul x.body.box

abbrev reel (d : Batch M.N) : Rib (x.atBatch d) (x.endBatch d) :=
  Rib.assoc d x.left.box x.right.box

abbrev turnRight (d) := v.ribAir B.edict.st (x.reel d)

variable {c d : Batch M.N} (f : Tape M c d)

theorem turn_sq :
    (x.leg f).airMap _ _ ≫ₐ (x.turnRight v d).hom =
      (x.turnRight v c).hom ≫ₐ (f.wr x.body.box).airMap _ _ := by
  let g : MX M c d := fun i _ => f.val i
  have h := congrArg (v.airMap B.edict.st)
    (Rib.assoc_left g x.left.box x.right.box)
  rw [Viewer.airMap_seq, Viewer.airMap_seq] at h
  exact h.symm

theorem neutral (h : (f.wr x.body.box).Neutral B.edict.st v.lamp) :
    (x.leg f).Neutral B.edict.st v.lamp := by
  rw [Tape.neutral_iff_air] at *
  rw [(x.turnRight v d).seq_hom_eq_iff.mp (x.turn_sq v f)]
  exact ((x.turnRight v c).hom_isIso.seq h).seq (x.turnRight v d).inv_isIso

end Punch.Dot

namespace Punch

variable [AddCommGroup D] [SmallCategory T] {B : Playbill M D ι} {G : Graph}
    (X : Punch B G T) {v : Viewer M} {a b : Stamp M} {w : Kite M a b}

/-- Geometric setup shared across stamp changes. -/
structure Taut : Prop where
  setup : B.Setup
  ruler : X.ruler.Runs B.edict
  pad : 0 ≤ B.edict.st.pad
  heading : B.edict.head.Valid B.edict.st.F

namespace Taut

variable {X} (t : X.Taut) {x : X.Dot}
include t

section
omit [Serre.Available]

theorem pair (x : X.Dot) : LoadPair M B.edict.st x.left x.right :=
  Abacus.pair (a := X.abacus B.stamp) t.setup t.ruler.accepts _ _

theorem draft (hx : x.Live) :
    Draftable B.edict.st x.body.tag.width x.body.box :=
  (pair t x).prod.draftable t.pad (t.heading.bright hx).1

variable {r} (p : X.placed a r)
include p

theorem good : X.Good a := X.good t.setup t.pad t.heading t.ruler.accepts p

theorem fits (x : X.Dot) : a.Fits B.edict.st x.body.box :=
  (t.pair x).fits (p.seed _) (p.packet _)
end

theorem tacks {r r'} (p : X.placed a r) (q : X.placed b r')
    (k : w.OpenSky B.edict.st v.lamp B.outer) : X.Tacks v w where
  support := k.support
  lifts {x} hx := Kite.Rig.map (k.blows _ _ (t.draft hx) (t.fits p x) (t.fits q x))
    (fun f h => x.neutral v f h.2.2)


end Taut

namespace Dot

variable {X} (x : X.Dot) (o : Office M D)
    (l : ∀ {p}, Valuable B.edict.st B.edict.head p → o.Rules B.edict.st p)

/-- On right-associated batches, cut read directly (standard receipts). -/
def endCell (d : Batch M.N) : Sheet M.N D :=
  { box := x.endBatch d, tag := x.body.tag }

abbrev strip (d) (k) := o.airRoom B.edict.st (x.endCell d) k

/-- On left-associated batches, same via the rib. -/
def shadow (d) (k) := (x.turnRight o.toViewer d).inv.push (x.strip o d k)

theorem push_shadow (d k) :
    (x.turnRight o.toViewer d).hom.push (x.shadow o d k) = x.strip o d k := by
  erw [shadow,← Mor.seq_push,IsoA.inv_hom,Mor.aid_push]

variable (hx : x.Live)
include l hx

theorem keeps (k : Bool) {c d} (f : Tape M c d)
    (u : Swarm B.edict.st x.body.tag.width (x.endBatch c))
    (v : Swarm B.edict.st x.body.tag.width (x.endBatch d))
    (s : (f.wr x.body.box).Sends B.edict.st (o.rate x.body k) (o.rate x.body k))
    (j : (f.wr x.body.box).Fills B.edict.st (o.rate x.body k) (o.rate x.body k)) :
    ((x.leg f).airMap _ _).push (x.shadow o c k) = x.shadow o d k := by
  have rc := l (p := x.endCell c) ⟨u,hx⟩
  have rd := l (p := x.endCell d) ⟨v,hx⟩
  have eq : ((f.wr x.body.box).airMap _ _).push (x.strip o c k) = x.strip o d k :=

    le_antisymm ((rc.sends_iff rd _ k k).mp s) ((rc.fills_iff rd _ k k).mp j)
  rw [(x.turnRight o.toViewer d).seq_hom_eq_iff.mp (x.turn_sq o.toViewer f),
    Mor.seq_push,Mor.seq_push,push_shadow,eq]
  rfl

theorem shadow_stamp {a : Stamp M} (k : Bool)
    (g : X.Good a)
    (u : Swarm B.edict.st x.body.tag.width (x.endBatch a.batch))
    (w : (o.rate x.body k).Weaves B.edict.st x.body.tag.width) :
    x.shadow o a.batch k = o.airRoom B.edict.st (x.plate a) k := by
  have va := g hx
  have tag : (x.plate a).tag = x.body.tag := tagLoad a x.left x.right
  have sw := va.swarm
  rw [tag] at sw
  have rc := l va
  have rd := l (p := x.endCell a.batch) ⟨u,hx⟩
  obtain ⟨f,j⟩ := w sw u (x.reel a.batch) o.mask
  have r : o.rate (x.plate a) k = o.rate x.body k := congrArg (fun z => o.duo.cut z.yaw k) tag
  let e := x.turnRight o.toViewer a.batch
  have p : e.hom.push (o.airRoom B.edict.st (x.plate a) k) ≤ x.strip o a.batch k :=
    (rc.sends_iff rd ((x.reel _).hom.tape o.mask) k k).mp (by rw [r]; exact f)
  apply le_antisymm
  · exact (rd.sends_iff rc ((x.reel _).inv.tape o.mask) k k).mp (by rw [r]; exact j)
  · have m := e.inv.push_mono p
    erw [← Mor.seq_push,e.hom_inv,Mor.aid_push] at m
    exact m


end Dot

namespace Taut
variable {X} (t : X.Taut) {o : Office M D}
    (l : ∀ {p}, Valuable B.edict.st B.edict.head p → o.Rules B.edict.st p)
    {r r' : ℝ} (p : X.placed a r) (q : X.placed b r')
    (k : w.Sepia o B.edict B.outer)

include l in
theorem paint {x : X.Dot} (hx : x.Live) (i) :
    ((t.tacks (v := o.toViewer) p q k.toOpenSky).iso hx).hom.push
      (o.airRoom B.edict.st (x.plate a) i) = o.airRoom B.edict.st (x.plate b) i := by
  have d := t.draft hx
  have f := t.fits p x
  have g := t.fits q x
  have rib := k.weaves hx i
  obtain ⟨A,M,H,N⟩ := k.blows _ _ d f g
  obtain ⟨a₁,m₁,h₁,n₁⟩ := k.fords hx i _ d f g
  rw [← x.shadow_stamp o l hx i (t.good p) A.1 rib, ← x.shadow_stamp o l hx i (t.good q) H.1 rib]
  have j := t.tacks (v := o.toViewer) p q k.toOpenSky
  exact (j.string hx).push _ _ (x.shadow o w.mid i) (x.shadow o w.left i)
    (x.shadow o w.right i)
    (x.keeps o l hx i _ A.1 A.2.1 a₁.1 a₁.2)
    (x.keeps o l hx i _ M.1 M.2.1 m₁.1 m₁.2)
    (x.keeps o l hx i _ H.1 H.2.1 h₁.1 h₁.2)
    (x.keeps o l hx i _ N.1 N.2.1 n₁.1 n₁.2)


end Taut
end Punch
end OAI.NumberTheory.Langlands.LatticeModifications.PIT
