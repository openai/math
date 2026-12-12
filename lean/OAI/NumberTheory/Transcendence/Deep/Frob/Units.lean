module

public import OAI.NumberTheory.Transcendence.Geo.Log.LogSch
public import OAI.NumberTheory.Transcendence.Geo.Point.CartNat

/-!
# From schemes over a base to log families

* `LogFam.ofOver` and `ofSFT` put trivial log structures on schemes.
* `LogFam.DMap.ofOver`, `LogFam.DMap.ofSFT`, `SFT.CartNat.units` lift diagram maps.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.LogFam

open LogSch

variable {S T : Scheme.{0}}

/-- Trivial-log functor. -/
@[implicit_reducible]
def ofOver (S : Scheme.{0}) : Over S ⥤ LogFam (units S) where
  obj X := ⟨units X.left, unitsMap X.hom⟩
  map f := homMk (unitsMap f.left) (toUnits_ext (Over.w f))
  map_id _ := hom_ext (unitsMap_id _)
  map_comp _ _ := hom_ext (unitsMap_comp ..)

@[implicit_reducible]
def forgetOver (S : Scheme.{0}) : SFT S ⥤ Over S where
  obj X := Over.mk X.π
  map f := Over.homMk f.hom f.over
  map_id _ := Over.OverMorphism.ext rfl
  map_comp _ _ := Over.OverMorphism.ext rfl

/-- Trivial-log functor on SFT. -/
@[implicit_reducible]
def ofSFT (S : Scheme.{0}) : SFT S ⥤ LogFam (units S) where
  obj X := ⟨units X.X, unitsMap X.π⟩
  map f := homMk (unitsMap f.hom) (toUnits_ext f.over)
  map_id _ := hom_ext (unitsMap_id _)
  map_comp _ _ := hom_ext (unitsMap_comp ..)

lemma forgetOver_comp (S : Scheme.{0}) : forgetOver S ⋙ ofOver S = ofSFT S := rfl

@[simp] lemma ofOver_total (X : Over S) :
    ((ofOver S).obj X).total = units X.left := rfl
@[simp] lemma ofOver_π (X : Over S) :
    ((ofOver S).obj X).π = unitsMap X.hom := rfl
@[simp] lemma ofOver_map {X Y : Over S} (f : X ⟶ Y) :
    ((ofOver S).map f).hom = unitsMap f.left := rfl

@[simp] lemma ofSFT_total (X : SFT S) :
    ((ofSFT S).obj X).total = units X.X := rfl
@[simp] lemma ofSFT_π (X : SFT S) :
    ((ofSFT S).obj X).π = unitsMap X.π := rfl
@[simp] lemma ofSFT_map {X Y : SFT S} (f : X ⟶ Y) :
    ((ofSFT S).map f).hom = unitsMap f.hom := rfl

variable {J : Type*} [Category* J]

namespace DMap

section

variable {B : LogSch} {F : J ⥤ LogFam B}

def underlying (F : J ⥤ LogFam B) : J ⥤ Scheme :=
  (F ⋙ LogFam.forget B) ⋙ LogSch.forget

/-- The natural transformation of underlying schemes. -/
def baseNat {C : LogSch} {u : B ⟶ C} {G : J ⥤ LogFam C} (f : DMap F G u) :
    underlying F ⟶ underlying G :=
  Functor.whiskerRight f.total LogSch.forget

@[simp] lemma baseNat_app {C : LogSch} {u : B ⟶ C} {G : J ⥤ LogFam C}
    (f : DMap F G u) (j : J) : f.baseNat.app j = (f.app j).hom.hom := rfl

variable {u : B ⟶ units T} {G : J ⥤ Over T}

def toOver (f : underlying F ⟶ G ⋙ Over.forget T)
    (e : ∀ j, f.app j ≫ (G.obj j).hom = (F.obj j).π.hom ≫ u.hom) :
    DMap F (G ⋙ LogFam.ofOver T) u where
  app j := ⟨toUnits _ (f.app j), toUnits_ext (e j)⟩
  naturality h := toUnits_ext (f.naturality h)

@[simp] lemma toOver_app (f : underlying F ⟶ G ⋙ Over.forget T)
    (e) (j : J) :
    ((toOver (u := u) f e).app j).hom = toUnits _ (f.app j) := rfl

lemma ext_toOver {f g : DMap F (G ⋙ LogFam.ofOver T) u}
    (h : ∀ j, (f.app j).hom.hom = (g.app j).hom.hom) : f = g :=
  DMap.ext (funext fun j => Map.ext (toUnits_ext (h j)))

end

variable (u : S ⟶ T)

section
variable {F : J ⥤ Over S} {G : J ⥤ Over T}

def ofOver (f : F ⋙ Over.forget S ⟶ G ⋙ Over.forget T)
    (e : ∀ j, f.app j ≫ (G.obj j).hom = (F.obj j).hom ≫ u) :
    DMap (F ⋙ LogFam.ofOver S) (G ⋙ LogFam.ofOver T) (unitsMap u) where
  app j := ⟨unitsMap (f.app j), toUnits_ext (e j)⟩
  naturality h := toUnits_ext (f.naturality h)

@[simp] lemma ofOver_app (f : F ⋙ Over.forget S ⟶ G ⋙ Over.forget T)
    (e) (j : J) :
    ((ofOver u f e).app j).hom = unitsMap (f.app j) := rfl

lemma isBC_ofOver (f : F ⋙ Over.forget S ⟶ G ⋙ Over.forget T)
    (sq : ∀ j, IsPullback (f.app j) (F.obj j).hom (G.obj j).hom u) :
    (ofOver u f (fun j => (sq j).w)).IsBC :=
  ⟨unitsMap_strict u, fun j => ⟨unitsMap_strict _, unitsMap_strict _, sq j⟩⟩

end

variable {F : J ⥤ SFT S} {G : J ⥤ SFT T}

def ofSFT (f : F ⋙ SFT.forget S ⟶ G ⋙ SFT.forget T)
    (e : ∀ j, f.app j ≫ (G.obj j).π = (F.obj j).π ≫ u) :
    DMap (F ⋙ LogFam.ofSFT S) (G ⋙ LogFam.ofSFT T) (unitsMap u) :=
  ofOver u (F := F ⋙ forgetOver S) (G := G ⋙ forgetOver T) f e

@[simp] lemma ofSFT_app (f : F ⋙ SFT.forget S ⟶ G ⋙ SFT.forget T)
    (e) (j : J) :
    ((ofSFT u f e).app j).hom = unitsMap (f.app j) := rfl

lemma isBC_ofSFT (f : F ⋙ SFT.forget S ⟶ G ⋙ SFT.forget T)
    (sq : ∀ j, IsPullback (f.app j) (F.obj j).π (G.obj j).π u) :
    (ofSFT u f (fun j => (sq j).w)).IsBC :=
  isBC_ofOver u (F := F ⋙ forgetOver S) (G := G ⋙ forgetOver T) f sq

end DMap
end OAI.NumberTheory.Transcendence.LogFam

namespace AlgebraicGeometry.SFT.CartNat

open OAI.NumberTheory.Transcendence LogSch LogFam

variable {S T : Scheme.{0}} {J : Type*} [Category* J]
    {u : S ⟶ T} {F : J ⥤ SFT S} {G : J ⥤ SFT T} (c : CartNat u F G)

/-- Strict log base change induced by cartesian base change of schemes. -/
def units : DMap (F ⋙ ofSFT S) (G ⋙ ofSFT T) (unitsMap u) :=
  .ofSFT u c.toNat (fun j => (c.app j).over)

@[simp] lemma units_app (j : J) :
    (c.units.app j).hom = unitsMap (c.app j).hom := rfl

lemma isBC_units : c.units.IsBC :=
  DMap.isBC_ofSFT u c.toNat (fun j => (c.app j).pb)

end AlgebraicGeometry.SFT.CartNat
