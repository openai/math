module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Tour
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Tube.TubeOps

/-! Authorization for routes on a germ of ticks -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight

open PIT Supply Filter
open scoped Ac

open _root_.CategoryTheory Cuisine Germs

variable {I : Type} {M : Machine I} {I' : Type} {N : Machine I'}
variable {T : Type} {l : Filter T} {H : Heart} {Z : Type}
variable [Serre.Available.{0}]


namespace Tube
variable (a : Tube l H M)

abbrev Parcel (T : Type) (M : Machine I) := T → Batch M.N

/-- License for parcel transfer. -/
structure Manifest where
  allows {p q : Parcel T M} : Arrow p q → Prop
  iso {p q : Parcel T M} (f : Arrow p q) : allows f → IsIso (a.send f)

variable {a}
namespace Manifest
variable (m : a.Manifest)

/-- Legal path witnessed by glyphs (arrows). -/
inductive Path : {p q : Parcel T M} → (a.obj p ≅ a.obj q) → Prop
  | atom {p q} (f : Arrow p q) (h : m.allows f)
      (i : a.obj p ≅ a.obj q) (e : a.send f = i.hom) : Path i
  | symm {p q} {i : a.obj p ≅ a.obj q} : Path i → Path i.symm
  | trans {p q r} {i : a.obj p ≅ a.obj q} {j : a.obj q ≅ a.obj r} :
      Path i → Path j → Path (i ≪≫ j)

end Manifest

def readArrow (a : Tube l H M) : Tour.Model (Arrow (T := T) (M := M)) (Germs l H.C) where
  obj := a.obj
  edge := a.send

abbrev Transport (T : Type) (M : Machine I) {X : Type} (E : X → X → Type) :=
  Tour.View E (Arrow (T := T) (M := M))

variable {X : Type} {E : X → X → Type} {x y : X}

abbrev trip (a : Tube l H M) (f : Transport T M E) := f.comp a.readArrow

namespace Manifest
variable (m : a.Manifest) (s : Tour E x y) (f : Transport T M E)

abbrev Covers := s.All fun e => m.allows (f.edge e)

theorem valid (h : m.Covers s f) : s.Valid (a.trip f) :=
  h.mono fun _ k => m.iso _ k

theorem path (h : m.Covers s f) : m.Path (s.eval (a.trip f) (m.valid s f h)) := by
  induction s with
  | atom e => exact .atom (f.edge e) h _ rfl
  | symm _ ih => exact (ih h).symm
  | trans _ _ ih jh => exact (ih h.1).trans (jh h.2)

end Manifest

/-- Grain transfer. -/
abbrev Hop (M : Machine I) {X : Type} (E : X → X → Type) := Tour.View E (Shoot M)

def readShoot (a : Tube l H M) : Tour.Model (Shoot M) (Germs l H.C) where
  obj := a.rate
  edge := a.stroke

abbrev mount (a : Tube l H M) (f : Hop M E) := f.comp a.readShoot

abbrev Admits (a : Tube l H M) {v w} (g : Shoot M v w) :=
  a.seed v ∧ a.seed w ∧ a.ok g

theorem raft (s : Tour E x y) (f : Hop M E) (h : s.Valid (a.mount f))
    (k : s.All fun e => a.Admits (f.edge e)) :
    a.Raft (s.eval (a.mount f) h) := by
  induction s with
  | atom e => exact .atom k.1 k.2.1 (f.edge e) k.2.2 _ rfl
  | symm _ ih => exact (ih h k).symm
  | trans _ _ ih jh => exact (ih h.1 k.1).trans (jh h.2 k.2)

