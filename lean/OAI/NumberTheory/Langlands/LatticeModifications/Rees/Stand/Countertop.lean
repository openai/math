module
public import OAI.NumberTheory.Langlands.LatticeModifications.Front
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Packet

/-!
Positive binary Peak packet panel
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rees
open Peak PIT Supply Lab Wall
open _root_.CategoryTheory DG Filter

variable {r : Roster} {S : Shape r}
  {I : Type} {B : Machine I} {x y : Pod S B} {v : Arena S B}
  {p : Duo x y v}




structure Stand (p : Duo x y v) (a : v.Bids) where
  fits : p.Fits
  slots : Disjoint x.F.slots y.F.slots
  regions : ∀ᶠ i in v.wharf.st.U.f, Disjoint (x.wharf.region i) (y.wharf.region i)
  basic : (v.edict a).Basic
  links : p.Links a
  j : ℚ

namespace Stand
variable {a : v.Bids} (d : Stand p a)

@[instance_reducible]
def swap : Stand p.flip a :=
  ⟨d.fits.flip,d.slots.symm,d.regions.mono (fun _ h => h.symm),d.basic,d.links.swap,d.j⟩

@[instance_reducible]
def point (s : x.edict.Packet) (t : y.edict.Packet) : (v.edict a).Packet :=
  (Duo.cap_fits d.links d.slots d.j s).act.obj t

def braid (s : x.edict.Packet) (t : y.edict.Packet) :
    Rib (d.point s t).val.box (d.swap.point t s).val.box :=
  Rib.braid _ _

lemma tag_switch (s t) : (d.point s t).val.tag = (d.swap.point t s).val.tag := by
  exact Entry.ext (add_comm _ _) (add_comm _ _) (add_right_comm _ _ _)

lemma pass (s t) : (v.edict a).loom.Pass (d.point s t).val (d.swap.point t s).val (d.braid s t) :=
  Loom.pass d.basic.good (d.tag_switch ..) (Rib.guarded_braid d.basic.good _ _)

@[instance_reducible]
def turn (s t) : d.point s t ≅ d.swap.point t s := (d.pass s t).iso

variable {s s' : x.edict.Packet} {t t' : y.edict.Packet}

def vertical (s : x.edict.Packet) (g : MX B t.val.box t'.val.box) :
    MX (v.turret.machine B) (d.point s t).val.box (d.point s t').val.box :=
  ((v.legacy p.right).act g).wl _

def horizontal (t : y.edict.Packet) (f : MX B s.val.box s'.val.box) :
    MX (v.turret.machine B) (d.point s t).val.box (d.point s' t).val.box :=
  ((v.legacy p.left).act f).wr _

lemma reverse (f : MX B s.val.box s'.val.box) (t : y.edict.Packet) :
    (d.braid s t).hom.seq (d.swap.vertical t f) =
    (d.horizontal t f).seq (d.braid s' t).hom :=
  Rib.braid_left _ _

lemma go_v {g} (h : y.edict.program.Go false t.val t'.val g) (s) :
    (v.edict a).program.Go false (d.point s t).val (d.point s t').val (d.vertical s g) :=
  let k := d.links.right
  Program.Go.wl (k.obj t.ok) (k.obj t'.ok) (Duo.cap d.links d.j s).ok (k.go h t'.ok)

lemma go_h {f} (h : x.edict.program.Go false s.val s'.val f) (t) :
    (v.edict a).program.Go false (d.point s t).val (d.point s' t).val (d.horizontal t f) := by
  have k := Program.Go.seq (d.swap.point t s').ok
    (Program.Go.seq (d.swap.point t s).ok (d.pass s t).1 (d.swap.go_v h t)) (d.pass s' t).2
  rwa [reverse, MX.assoc, Rib.hom_inv, MX.seq_id] at k

@[instance_reducible]
def row (s : x.edict.Packet) : y.edict.Packet ⥤ (v.edict a).Packet :=
  (Duo.cap_fits d.links d.slots d.j s).act

@[instance_reducible]
def col (t : y.edict.Packet) : x.edict.Packet ⥤ (v.edict a).Packet :=
  (d.swap.row t).copyObj (fun s => d.point s t) (fun s => (d.turn s t).symm)

def colTurn (t) : d.col t ≅ d.swap.row t :=
  ((d.swap.row t).isoCopyObj _ _).symm

lemma row_arrow {g} (h : y.edict.program.Go false t.val t'.val g) (s) :
    (d.row s).map (y.edict.program.arrow t t' g) =
    (v.edict a).program.arrow (d.point s t) (d.point s t') (d.vertical s g) :=
  (Duo.cap_fits d.links d.slots d.j s).arrow h


lemma col_arrow {f} (h : x.edict.program.Go false s.val s'.val f) (t) :
    (d.col t).map (x.edict.program.arrow s s' f) =
    (v.edict a).program.arrow (d.point s t) (d.point s' t) (d.horizontal t f) := by
  erw [← cancel_mono ((d.colTurn t).hom.app s'), (d.colTurn t).hom.naturality, row_arrow _ h]
  exact Program.arrow_square (p := d.point s t) (q := d.swap.point t s) (d.pass s t).1 (d.pass s' t).1 (d.go_h h t) (d.swap.go_v h t)
    (by rw [reverse]; exact .refl _)


include d in
lemma up_uses {f} (h : x.edict.program.Go false s.val s'.val f) :
    ((v.legacy p.left).act f).Uses (v.edict a).st.U (fun i => x.wharf.region i.2) := by
  have t := x.edict.loom.uses h
  have g' : Tendsto Prod.snd (v.edict a).st.U.f x.edict.loom.U.f := by
    change Tendsto Prod.snd (v.turret.frame v.wharf.st.U).f x.wharf.st.U.f
    rw [d.fits.left.uf]; exact v.turret.snd _
  filter_upwards [g'.eventually t] with i hi
  exact fun _ => hi _

lemma together {f g} (h : x.edict.program.Go false s.val s'.val f)
    (k : y.edict.program.Go false t.val t'.val g) :
    MX.Same (v.edict a).st.U ((d.horizontal t f).seq (d.vertical s' g))
      ((d.vertical s g).seq (d.horizontal t' f)) :=
  (d.up_uses h).interchange (d.swap.up_uses k) ((v.turret.snd _).eventually d.regions)

lemma interchange (f : s ⟶ s') (g : t ⟶ t') :
    (d.col t).map f ≫ (d.row s').map g = (d.row s).map g ≫ (d.col t').map f := by
  have h := x.edict.program.go_rep f
  have k := y.edict.program.go_rep g
  rw [← x.edict.program.arrow_rep f, ← y.edict.program.arrow_rep g]
  rw [col_arrow _ h, col_arrow _ h, row_arrow _ k, row_arrow _ k]
  exact Program.arrow_square (d.go_h h _) (d.go_h h _) (d.go_v k _) (d.go_v k _)
    (d.together h k)

@[instance_reducible]
def bin : x.edict.Packet ⥤ y.edict.Packet ⥤ (v.edict a).Packet where
  obj s := d.row s
  map f := { app := fun t => (d.col t).map f, naturality := fun _ _ g => (d.interchange f g).symm }
  map_id _ := NatTrans.ext (funext fun t => (d.col t).map_id _)
  map_comp _ _ := NatTrans.ext (funext fun t => (d.col t).map_comp _ _)


lemma bin_obj (s) : d.bin.obj s = d.row s := rfl

lemma bin_flip (t) : d.bin.flip.obj t = d.col t := rfl

def move (f : MX B s.val.box s'.val.box) (g : MX B t.val.box t'.val.box) :=
  (d.horizontal t f).seq (d.vertical s' g)

lemma go {f g} (h : x.edict.program.Go false s.val s'.val f)
    (k : y.edict.program.Go false t.val t'.val g) :
    (v.edict a).program.Go false (d.point s t).val (d.point s' t').val (d.move f g) :=
  Program.Go.seq (d.point s' t).ok (d.go_h h t) (d.go_v k s')

lemma arrow {f g} (h : x.edict.program.Go false s.val s'.val f)
    (k : y.edict.program.Go false t.val t'.val g) :
    (d.col t).map (x.edict.program.arrow s s' f) ≫
      (d.row s').map (y.edict.program.arrow t t' g) =
    (v.edict a).program.arrow (d.point s t) (d.point s' t') (d.move f g) := by
  rw [col_arrow _ h, row_arrow _ k]
  exact (v.edict a).program.arrow_comp (d.go_h h _) (d.go_v k _)

end Stand
end OAI.NumberTheory.Langlands.LatticeModifications.Rees
