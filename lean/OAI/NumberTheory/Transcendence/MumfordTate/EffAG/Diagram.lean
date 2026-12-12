module

public import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.Rep
public import OAI.NumberTheory.Transcendence.Geo.Point.CartNat
public import OAI.NumberTheory.Transcendence.Eff.MoreData
public import OAI.NumberTheory.Transcendence.MumfordTate.Refine.Cube

/-! # Finite diagrams of schemes

Use `[∀ j, AGFrame (F.obj j)]`, `diagramData F`.
For bundling or searches use `DDiagram J R`.

Assumptions on the index category:
`[SmallCategory J] [ERep J] [∀ i j : J, ERep (i ⟶ j)]`.
For finite categories, one should assume `finCatData J` as input to the algorithm.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.Effective

/-- The data of a finite category. -/
def finCatData (J : Type) [SmallCategory J] [ERep J] [∀ i j : J, ERep (i ⟶ j)] : ETask :=
  finData J ∧ₑ
  (INPUT i j : J, finData (i ⟶ j)) ∧ₑ
  (INPUT j : J, getE (𝟙 j)) ∧ₑ
  (INPUT (i j k : J) (f : i ⟶ j) (g : j ⟶ k), getE (f ≫ g))

variable {J K : Type} [SmallCategory J] [SmallCategory K]

/-- The data of a functor between finite categories. -/
instance [ERep J] [∀ i j : J, ERep (i ⟶ j)]
    [ERep K] [∀ i j : K, ERep (i ⟶ j)] : ERep (J ⥤ K) :=
  ⟨fun F => getE F.obj ∧ₑ (INPUT (i j : J) (f : i ⟶ j), getE (F.map f))⟩

section
variable {C : Type*} [Category* C] [ERep J]
variable (F G : J ⥤ C) [∀ j, ERep (F.obj j ⟶ G.obj j)]

instance repNatTrans : ERep (F ⟶ G) :=
  .via NatTrans.app

instance : ERep (NatTrans F G) :=
  repNatTrans F G

instance : ERep (F ≅ G) := .via Iso.hom

end

instance repOpposite {ι : Type*} [ERep ι] : ERep ιᵒᵖ :=
  .via Opposite.unop

instance repOpHom (i j : Jᵒᵖ) [ERep (j.unop ⟶ i.unop)] : ERep (i ⟶ j) :=
  .via Quiver.Hom.unop

instance repProdHom (p q : J × K)
    [ERep (p.1 ⟶ q.1)] [ERep (p.2 ⟶ q.2)] : ERep (p ⟶ q) :=
  repProd

/-- Arrows in a preorder. In particular, arrows of `Cube ι` have trivial names. -/
instance repPreorderHom {ι : Type} [Preorder ι] (i j : ι) : ERep (i ⟶ j) :=
  ⟨fun _ => idleE⟩

/-- Displayed diagram of schemes. -/
structure DDiagram (J : Type) [SmallCategory J] (R : Type) [CommRing R] where
  obj : J ⥤ SchFT R
  [frame : ∀ j, AGFrame (obj.obj j)]

attribute [instance] DDiagram.frame

variable {R S : Type} [CommRing R] [CommRing S]

instance : Coe (DDiagram J R) (J ⥤ SchFT R) :=
  ⟨DDiagram.obj⟩

def displayDiagram (F : J ⥤ SchFT R) [∀ j, AGFrame (F.obj j)] : DDiagram J R :=
  { obj := F }

section
variable [ERep J] [∀ i j : J, ERep (i ⟶ j)] [ERep R]

/-- The data of a diagram of schemes. -/
def diagramData (F : J ⥤ SchFT R) [∀ j, AGFrame (F.obj j)] : ETask :=
  (INPUT j, schemeData (F.obj j)) ∧ₑ
  (INPUT (i j : J) (f : i ⟶ j), getE (F.map f))

instance : ERep (DDiagram J R) :=
  ⟨fun F => diagramData F.obj⟩

end

instance [ERep J] [ERep R]
    (u : Sp R ⟶ Sp S)
    (F : J ⥤ SchFT R) [∀ j, AGFrame (F.obj j)]
    (G : J ⥤ SchFT S) [∀ j, AGFrame (G.obj j)] : ERep (SFT.CartNat u F G) :=
  .via SFT.CartNat.app

/-! ## Instance inference for diagrams -/

instance frameComp {C D : Type*} [Category* C] [Category* D]
    (F : C ⥤ D) (G : D ⥤ SchFT R)
    (i : C) [fr : AGFrame (G.obj (F.obj i))] :
    AGFrame ((F ⋙ G).obj i) := fr

instance frameConst (X : SchFT R) [fr : AGFrame X] (j : J) :
    AGFrame (((Functor.const J).obj X).obj j) := fr

instance framePairDiag (F G : J ⥤ SchFT R) (j : J)
    [AGFrame (F.obj j)] [AGFrame (G.obj j)] :
    AGFrame ((F.prod' G ⋙ SFT.prodFunctor (Sp R)).obj j) :=
  AGFrame.frameProd (F.obj j) (G.obj j)

instance frameProdDiag (F : J ⥤ SchFT R) (G : K ⥤ SchFT R) (p : J × K)
    [AGFrame (F.obj p.1)] [AGFrame (G.obj p.2)] :
    AGFrame ((F.prod G ⋙ SFT.prodFunctor (Sp R)).obj p) :=
  AGFrame.frameProd (F.obj p.1) (G.obj p.2)

end OAI.NumberTheory.Transcendence.Effective
