module

public import OAI.NumberTheory.Langlands.LatticeModifications.Chord.Scope
public import OAI.NumberTheory.Langlands.Performance

/-!
# The actor quiver and a device readout
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Chord

set_option backward.isDefEq.lazyProjDelta false
open _root_.CategoryTheory DG Kneeboard Graph Rep Crank
open scoped Ac

namespace Crew

variable {N : Ac.{0}} [Tensor N] {C : DGCat.{0}} [Stable C]
variable (t : Performance C N)

def shape (N : Ac.{0}) : Graph := ⟨N, Mor⟩

def crew : (shape N).Rep (Enh C C) where
  obj := t.actor
  map f := (t.perform.arrow f).choose

abbrev cast := shadow (crew t)

def line (a : N) := (cast t).obj a

def edge {a b : N} (g : Mor a b) : line t a ⟶ line t b := (cast t).map g

abbrev act {X Y : C.Obj} {a b : N} (f : X ⟶ Y) (g : Mor a b) :
    (line t a).obj X ⟶ (line t b).obj Y := t.action.map (C.triCat.packMor f) g

theorem mono {X Y : C.Obj} (f : X ⟶ Y) (a : N) :
    act t f (aid a) = (line t a).map f := t.actor_map a (C.triCat.packMor f)

theorem edge_id (X : C.Obj) {a b : N} (g : Mor a b) :
    act t (𝟙 X) g = (edge t g).app X :=
  (Orch.action_aid_left t.sound (C.triCat.pack X) g).trans
    (congrArg (fun u => u.app (C.triCat.pack X)) (t.perform.arrow g).choose_spec).symm

theorem act_eq {X Y : C.Obj} {a b : N} (f : X ⟶ Y) (g : Mor a b) :
    act t f g = (line t a).map f ≫ (edge t g).app Y := by
  rw [← mono, ← edge_id]
  have h := t.action.map_seq (C.triCat.packMor f) (aid _) (aid _) g
  rw [Mor.seq_aid, Mor.aid_seq] at h
  exact h

variable (x : (device (crew t)).Cell)

def band := (scope (crew t)).see x

def slip (a : N) : x.X.h ⋙ line t a ≅ line t a ⋙ x.X.h :=
  isoAt (band t x) a

def tilt (Z) (a : N) :
    (line t a).obj (x.X.h.obj Z) ≅ x.X.h.obj ((line t a).obj Z) :=
  (slip t x a).app Z

@[reassoc]
theorem tilt_nat {X Y} (f : X ⟶ Y) (a : N) :
    (line t a).map (x.X.h.map f) ≫ (tilt t x Y a).hom =
      (tilt t x X a).hom ≫ x.X.h.map ((line t a).map f) :=
  (slip t x a).hom.naturality f

theorem tilt_edge {a b : N} (g : Mor a b) (X) :
    (edge t g).app (x.X.h.obj X) ≫ (tilt t x X b).hom =
      (tilt t x X a).hom ≫ x.X.h.map ((edge t g).app X) :=
  congrArg (fun n => n.app X) ((band t x).hom.naturality g)

theorem tilt_act {X Y} {a b : N} (f : X ⟶ Y) (g : Mor a b) :
    act t (x.X.h.map f) g ≫ (tilt t x Y b).hom =
      (tilt t x X a).hom ≫ x.X.h.map (act t f g) := by
  rw [act_eq, act_eq, Category.assoc, tilt_edge, tilt_nat_assoc, Functor.map_comp]

def move : t.action.Move t.action x.X.exact.af where
  app X a := acIso (tilt t x X a)
  natural f g := tilt_act t x f.untri g

def readout : Readout t.action (device (crew t)) where
  slide := move t
  square {x y i} h X a := by
    change act t (atV i X) (aid a) ≫ (tilt t y X a).hom =
      (tilt t x X a).hom ≫ atV i ((line t a).obj X)
    rw [mono]
    exact congrArg (fun n => (n.app a).app X) ((scope (crew t)).seen h)

end Crew
end OAI.NumberTheory.Langlands.LatticeModifications.Chord
