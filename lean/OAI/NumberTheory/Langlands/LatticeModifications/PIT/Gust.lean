module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Kite.String.KiteString
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Punch
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Storage
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Plant

/-! # Specializing tape legs at live dots -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open scoped Ac
open _root_.CategoryTheory DG Filter

variable {I D ι T : Type} {M : Machine I}

def Playbill.outer (B : Playbill M D ι) : Region M :=
  fun i => (B.grove.hedge.region i ⊔ B.edict.region i)ᶜ

variable [AddCommGroup D] [SmallCategory T]

namespace Punch

variable {B : Playbill M D ι} {G : Graph} {X : Punch B G T}

abbrev Dot.atBatch (x : X.Dot) (d : Batch M.N) :=
  (d.mul x.left.box).mul x.right.box

variable {c d : Batch M.N} {x y : X.Dot}

def Dot.leg (x : X.Dot) (f : Tape M c d) :=
  (f.wr x.left.box).wr x.right.box

def Edge.atBatch (e : X.Edge x y) (d : Batch M.N) :
    MX M (x.atBatch d) (y.atBatch d) :=
  match e with
  | .nav _ g => (X.ruler.reel.map g).wl _
  | .stroke g _ => ((B.grove.mx _ (X.seeds.map g)).wl d).wr _

theorem Edge.at_stamp (e : X.Edge x y) (a : Stamp M) :
    e.atBatch a.batch = e.map a := by cases e <;> rfl

private theorem uses (s : B.Setup) {x y} (e : B.seeds.edge x y) :
    (B.grove.mx _ e).Uses B.edict.st.U B.grove.hedge.region := by
  rw [← s.station]
  cases e with
  | horizontal e _ => exact e.legal.supports.mono (fun _ h _ _ _ => h)
  | vertical x _ =>
    refine .of_forall (fun i _ _ _ => ?_)
    exact (Guard.coherent_ofRegion B.grove.hedge.region).identity ((B.grove.grain x).atom i)

abbrev Dot.kick (x : X.Dot) (f : MX M c d) := (f.wr x.left.box).wr x.right.box

theorem Edge.kick_square (e : X.Edge x y) (s : B.Setup)
    (h : X.ruler.Runs B.edict) {f : MX M c d} (u : f.Uses B.edict.st.U B.outer) :
    ((x.kick f).seq (e.atBatch d)).Same B.edict.st.U
      ((e.atBatch c).seq (y.kick f)) := by
  cases e with
  | nav i g =>
    refine (u.wr _).interchange (Loom.uses (h.go g)) (.of_forall fun i => ?_)
    exact disjoint_compl_left.mono_right le_sup_right
  | stroke g t =>
    have z := (u.interchange (uses s (X.seeds.map g)) (.of_forall fun i =>
      disjoint_compl_left.mono_right le_sup_left)).wr (X.ruler.sheet t).box
    rw [MX.wr_seq, MX.wr_seq] at z
    exact z

variable [Serre.Available.{0}] (v : Viewer M)

theorem Edge.gust (e : X.Edge x y) (s : B.Setup) (h : X.ruler.Runs B.edict)
    {f : Tape M c d} (u : f.Uses B.edict.st.U B.outer) :
    v.airMap B.edict.st (e.atBatch c) ≫ₐ (y.leg f).airMap _ _ =
      (x.leg f).airMap _ _ ≫ₐ v.airMap _ (e.atBatch d) := by
  let g : MX M c d := fun i _ => f.val i
  have z : g.Uses B.edict.st.U B.outer := u.mono (fun _ h _ => h)
  have a := v.airMap_same B.edict.st (e.kick_square s h z)
  rw [Viewer.airMap_seq, Viewer.airMap_seq] at a
  exact a.symm

end Punch

end OAI.NumberTheory.Langlands.LatticeModifications.PIT

/-! ## Switching with kites -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Punch

open scoped Ac
open _root_.CategoryTheory DG

variable {I D ι T : Type} [AddCommGroup D] [SmallCategory T] {M : Machine I}
    {B : Playbill M D ι} {G : Graph} (X : Punch B G T)
    (v : Viewer M) {a b : Stamp M} (w : Kite M a b)

structure Tacks : Prop where
  support : w.Rig fun f => f.Uses B.edict.st.U B.outer
  lifts {x : X.Dot} : x.Live → w.Rig fun f => (x.leg f).Neutral B.edict.st v.lamp

variable [Serre.Available.{0}] {X v w}
    {x y : X.Dot}

namespace Dot

variable (x : X.Dot) (v)

abbrev mast (c) :=
  v.airObj B.edict.st (x.atBatch c)

def run {c d} {f : Tape M c d}
    (h : (x.leg f).Neutral B.edict.st v.lamp) :
    IsoA (x.mast v c) (x.mast v d) :=
  ((Tape.neutral_iff_air ..).mp h).iso

end Dot

namespace Tacks

variable (t : X.Tacks v w)

def string (hx : x.Live) :
    Kite.String (x.mast v a.batch) (x.mast v b.batch)
      (x.mast v w.mid) (x.mast v w.left) (x.mast v w.right) :=
  ⟨x.run v (t.lifts hx).1, x.run v (t.lifts hx).2.1,
    x.run v (t.lifts hx).2.2.1, x.run v (t.lifts hx).2.2.2⟩

abbrev iso (hx : x.Live) := (t.string hx).iso

variable (s : B.Setup) (h : X.ruler.Runs B.edict)

include s h in
theorem natural (e : X.Edge x y) (hx : x.Live) (hy : y.Live) :
    v.airMap _ (e.atBatch a.batch) ≫ₐ (t.iso hy).hom =
      (t.iso hx).hom ≫ₐ v.airMap _ (e.atBatch b.batch) :=
  (t.string hx).natural (t.string hy)
    (v.airMap _ (e.atBatch _)) (v.airMap _ (e.atBatch _))
    (v.airMap _ (e.atBatch _)) (v.airMap _ (e.atBatch _)) (v.airMap _ (e.atBatch _))
    (e.gust v s h t.support.1) (e.gust v s h t.support.2.1)
    (e.gust v s h t.support.2.2.1) (e.gust v s h t.support.2.2.2)

def Lands (k : B.Film v) (ha : X.Good a) (hb : X.Good b) :=
  ∀ {x} (hx : Dot.Live x),
    k.Exposes (R := Wire.still (B := B) v) (ha hx) (hb hx) (t.iso hx)

def wire {k : B.Film v} {ha : X.Good a} {hb : X.Good b}
    (cuts : t.Lands k ha hb) :
    X.Wire k (Wire.still (B := B) v) ha hb where
  iso hx := t.iso hx
  cuts hx := cuts hx
  natural e hx hy := by
    rw [← e.at_stamp, ← e.at_stamp]
    exact t.natural s h e hx hy

end Tacks

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Punch
