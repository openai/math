module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Depot
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Screen
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Stage
public import OAI.NumberTheory.Langlands.LatticeModifications.DapClip
public import OAI.NumberTheory.Langlands.EmissionGather

/-!
# The bare depot

One for each mode.
No assumptions nor licenses for syntax; thus price and other book
expressions through this syntax do not depend on choices licensing stages.

-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission

open Supply Travel _root_.CategoryTheory Filter Topology
open scoped Ac

open DG PIT

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
variable {I J : Type} {S : Theme I} {T : Theme J} {U : UFrame I} {V : UFrame J}
variable {x : Years K S} {y : Years K T} {b : U.Branch V} {k : Shift x b y}

variable {L : Type} {W : UFrame L} {H : L → Type} {Z : ∀ i, UFrame (H i)}

namespace Years
variable (x U)

@[instance_reducible]
def lot (F : Face) (m : S.Records) : Lot K I where
  M := x.machine m
  v := x.viewer m
  wires i := (x i).wires
  hedge := (x.stage U).hedge m F

@[instance_reducible]
def screen (F : Face) (m : S.Records) :
    Screen (x.lot U F m) F.plainHead.eff (orth F) where
  house := (x.scene U F m).house
  eval := (x.scene U F m).eval

@[instance_reducible]
def cabin (c : Seal.Mode) : Cabin orth S.Records where
  hall := x.venue U c
  enter F G m := x.next U c F m G m
  incl F m n := x.next U c F m F n

end Years

@[instance_reducible]
def Calendar.projector (r : Calendar x b y) (F : Face) (m : S.Records) (n : T.Records) :
    Projector (x.lot U F m) (y.lot V F n) b :=
  ⟨r.scope m n⟩

abbrev Shift.projector (k : Shift x b y) (F : Face) (m : S.Records) (n : T.Records) :
    Projector (x.lot U F m) (y.lot V F n) b :=
  k.calendar.projector F m n

namespace Years

open scoped Classical in
def withTarget {X Y : DGCat.{0}} (f : X ⟶ Y) (Z : DGCat.{0}) [Stable Z] : X ⟶ Z :=
  if p : Y = Z then f ≫ eqToHom p else
    Classical.choice ((Stable.zero (C := X.bar ⤇ Z)).nonempty.map DMap.mk)

omit [Serre.Available] in
lemma withTarget_eq {X Y : DGCat.{0}} [Stable Y] (f : X ⟶ Y) :
    withTarget f Y = f := by simp [withTarget]

variable (x)

lemma reprise (f : V.Reindex U) (F : Face) (m : S.Records) :
    (x.lot U F m).hedge.Reprise f ((x.pull f).lot V F (m.pull f)).hedge :=
  ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,f.tendsto⟩

abbrev recast (c : Seal.Mode) (f : V.Reindex U) (F : Face) (m : S.Records) :=
  (((x.pull f).scene V F (m.pull f)).gen c).pre
    ((x.reprise f F m).seeds F.plainHead.eff)

def again (c : Seal.Mode) (f : V.Reindex U) (F : Face) (m : S.Records) :=
  (x.scene U F m).enter c ((x.pull f).venue V c F (m.pull f)) (.id _)
    (x.recast c f F m)

variable (π : (W.bind Z).Reindex U) (F : Face) (m : S.Records)

@[instance_reducible]
def clips : Clippings W (x.machine m) π.piece where
  flat := (x.lot U F m).hedge
  row i := ((x.pull (π.piece i)).lot (Z i) F (m.pull (π.piece i))).hedge

abbrev repeatBook (c : Seal.Mode) :=
  Lab.Catalog.family W fun i =>
    (x.pull (π.piece i)).venue (Z i) c F (m.pull (π.piece i))

abbrev clipRows (c : Seal.Mode) :=
  fun i => ((x.pull (π.piece i)).scene (Z i) F (m.pull (π.piece i))).gen c

def sing (c : Seal.Mode) :=
  (x.clips π F m).emulate (eff := F.plainHead.eff) (x.venue U c F m)
    (x.repeatBook π F m c) ((x.scene U F m).gen c) (x.clipRows π F m c)

end Years

/-- Canonical depot. -/
@[instance_reducible]
def bareDepot (K : Ac.{0}) [Tensor K] (c : Seal.Mode) : Depot K where
  fleet U x := x.cabin U c
  send {_ _ _ _ U V _ x y} k := ⟨fun F m n =>
    (k.projector F m n).emit c (x.screen U F m) (y.screen V F n)⟩
  twice {_ _ _ _ V} x f :=
    ⟨fun F m n => Years.withTarget (x.again c f F m) ((x.pull f).venue V c F n).C⟩
  sample {_ _ _ _ _ V W} x π :=
    ⟨fun F m n => Years.withTarget (x.sing π F m c)
      (Lab.Catalog.family W
        (fun i => (x.pull (π.piece i)).venue (V i) c F (n i))).book.C⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Emission
