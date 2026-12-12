module

public import OAI.NumberTheory.Transcendence.Geo.Point.Cart

/-!
# Base change for SFT diagrams

Convenience wrappers for diagrams used e.g. in measurements (§M).
-/

@[expose] public section
noncomputable section

open CategoryTheory

namespace AlgebraicGeometry.SFT

universe u v w
variable {J : Type w} [Category.{v} J] {S T U : Scheme.{u}}

/-- Base-change arrow between diagrams. -/
@[ext] structure CartNat (f : S ⟶ T) (F : J ⥤ SFT S) (G : J ⥤ SFT T) where
  app (j : J) : Cart f (F.obj j) (G.obj j)
  comm {j k : J} (h : j ⟶ k) : (app j).Comm (app k) (F.map h) (G.map h)

/-- Base change the diagram. -/
abbrev baseChangeDiag (G : J ⥤ SFT T) (f : S ⟶ T) : J ⥤ SFT S :=
  G ⋙ baseChangeFunctor f

def cartNat (G : J ⥤ SFT T) (f : S ⟶ T) : CartNat f (baseChangeDiag G f) G where
  app _ := cart _ _
  comm _ := comm_baseChange _ _

@[simp] lemma cartNat_app (G : J ⥤ SFT T) (f : S ⟶ T) (j : J) :
    (cartNat G f).app j = cart (G.obj j) f := rfl

namespace CartNat

variable {F F' : J ⥤ SFT S} {G G' : J ⥤ SFT T} {H : J ⥤ SFT U}
  {f : S ⟶ T} {g : T ⟶ U}

def toNat (a : CartNat f F G) : (F ⋙ forget S) ⟶ G ⋙ forget T where
  app j := (a.app j).hom
  naturality _ _ h := a.comm h

@[simp] lemma toNat_app (a : CartNat f F G) (j) : a.toNat.app j = (a.app j).hom := rfl

@[reassoc (attr := simp)]
lemma naturality (a : CartNat f F G) {j k} (h : j ⟶ k) :
    (F.map h).hom ≫ (a.app k).hom = (a.app j).hom ≫ (G.map h).hom :=
  a.comm h

@[simps] def id (F : J ⥤ SFT S) : CartNat (𝟙 S) F F where
  app _ := Cart.id _
  comm _ := Cart.comm_refl _

@[simps] def comp (a : CartNat f F G) (b : CartNat g G H) : CartNat (f ≫ g) F H where
  app j := (a.app j).comp (b.app j)
  comm h := (a.comm h).trans (b.comm h)

@[simps] def cast (a : CartNat f F G) {f' : S ⟶ T} (e : f = f') : CartNat f' F G where
  app j := (a.app j).cast e
  comm h := (a.comm h).cast e

@[simps] def liftMap (a : CartNat f F G) (a' : CartNat f F' G') (h : G ⟶ G') : F ⟶ F' where
  app j := (a.app j).liftMap (a'.app j) (h.app j)
  naturality j k l := by
    apply (a'.app k).hom_ext
    simp only [comp_hom, Category.assoc, naturality, naturality_assoc,
      Cart.liftMap_hom, Cart.liftMap_hom_assoc]
    rw [← comp_hom, ← comp_hom, h.naturality]

/-- Isomorphism between two pullbacks of the same diagram. -/
def iso (a : CartNat f F G) (b : CartNat f F' G) : F ≅ F' where
  hom := a.liftMap b (𝟙 _)
  inv := b.liftMap a (𝟙 _)
  hom_inv_id := by
    ext j : 2
    exact ((a.app j).iso (b.app j)).hom_inv_id
  inv_hom_id := by
    ext j : 2
    exact ((a.app j).iso (b.app j)).inv_hom_id

@[simp] lemma iso_app (a : CartNat f F G) (b : CartNat f F' G) (j : J) :
    (a.iso b).app j = (a.app j).iso (b.app j) := rfl

@[reassoc (attr := simp)]
lemma iso_hom (a : CartNat f F G) (b : CartNat f F' G) (j : J) :
    ((a.iso b).hom.app j).hom ≫ (b.app j).hom = (a.app j).hom :=
  Cart.iso_hom _ _

@[reassoc (attr := simp)]
lemma iso_inv (a : CartNat f F G) (b : CartNat f F' G) (j : J) :
    ((a.iso b).inv.app j).hom ≫ (a.app j).hom = (b.app j).hom :=
  Cart.iso_inv _ _

end CartNat
end AlgebraicGeometry.SFT
