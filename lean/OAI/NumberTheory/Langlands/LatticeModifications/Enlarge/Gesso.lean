module

public import OAI.NumberTheory.Langlands.LatticeModifications.Studio.Studio
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Shutter
public import OAI.NumberTheory.Langlands.AF.Scales

/-! # Retain annual strokes, then allow new edges and new strokes -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Enlarge

open _root_.CategoryTheory DG Filter
open scoped Ac

/-- An annual raw studio. Evaluate a packet separately each year; evaluations
need not be functorial year by year (the eventual relations matter). -/
structure Gesso (I ι : Type) where
  U : UFrame I
  H : I → Heart
  test : Test ι
  seed : Graph
  live : seed.Obj → test.Packet → Prop
  obj : seed.Obj → test.Packet → (i : I) → (H i).C
  map (x : seed.Obj) {p q : test.Packet} (f : p ⟶ q) (i : I) :
    Mor (obj x p i) (obj x q i)
  stroke {x y : seed.Obj} (e : seed.edge x y) (p : test.Packet) (i : I) :
    Mor (obj x p i) (obj y p i)

variable {I ι : Type}

namespace Gesso

variable (G : Gesso I ι)

abbrev plan := G.U.ranked (fun i => (G.H i).C)

def Bounded : Prop :=
  ∀ ⦃x p⦄, G.live x p → G.plan.ok (G.obj x p)

variable [Serre.Available.{0}]

abbrev heart := PIT.glass G.U G.H

@[implicit_reducible]
def studio : Studio ι where
  test := G.test
  heart := G.heart
  seed := G.seed
  roll := {
    live := G.live
    obj x p := G.plan.totalObj (G.obj x p)
    map x {_ _} f := G.plan.totalMap _ _ (G.map x f)
    stroke e p := G.plan.totalMap _ _ (G.stroke e p)
  }

end Gesso

/-- Recipe for adjoining edges using a larger coefficient space, leaving
the test category and all the vertices as they were. -/
structure Easel (G : Gesso I ι) where
  H : I → Heart
  via (i : I) : AF (G.H i).C (H i).C
  scales (i) : (via i).Scales 1
  edge : G.seed.Obj → G.seed.Obj → Type
  inc {x y} : G.seed.edge x y → edge x y
  stroke {x y} (e : edge x y) (p : G.test.Packet) (i : I) :
    Mor (via i (G.obj x p i)) (via i (G.obj y p i))

namespace Easel

variable {G : Gesso I ι} (E : Easel G)

/-- Enlarged studio by simply using the enlarged annual data. -/
@[implicit_reducible]
def larger : Gesso I ι where
  U := G.U
  H := E.H
  test := G.test
  seed := { G.seed with edge := E.edge }
  live := G.live
  obj x p i := E.via i (G.obj x p i)
  map x {_ _} f i := (E.via i).map (G.map x f i)
  stroke := E.stroke

@[implicit_reducible]
def enter : Graph.Map G.seed E.larger.seed where
  obj x := x
  map e := E.inc e

/-- Extends the old strokes and respects packet maps. Even before passing
to the rank limit it suffices to compare eventually for each fixed edge,
packet and packet arrow; no uniformity. -/
structure Works : Prop where
  old {x y} (e : G.seed.edge x y) (p : G.test.Packet) :
    G.live x p → G.live y p →
      ∀ᶠ i in G.U.f, E.stroke (E.inc e) p i = (E.via i).map (G.stroke e p i)
  square {x y} (e : E.edge x y) {p q : G.test.Packet} (f : p ⟶ q) :
    G.live x p → G.live x q → G.live y p → G.live y q →
      ∀ᶠ i in G.U.f,
        (E.via i).map (G.map x f i) ≫ₐ E.stroke e q i =
        E.stroke e p i ≫ₐ (E.via i).map (G.map y f i)

end Easel

end OAI.NumberTheory.Langlands.LatticeModifications.Enlarge
