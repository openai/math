module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Aff

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites

open CategoryTheory


/-!
# Displays over affines

A display presents a category over affine schemes. Its objects are literally indexed by
the affine. This lets display maps (functors over affines) preserve the affine of an object
definitionally. Displays of interest will satisfy a lifting property for flat affine maps
(`IsSite`); those are used as sites with the vertical fppf topology. A stronger condition
`IsPrest` means category fibered in groupoids; no prior stackification is required.
-/

variable (k : Type) [CommRing k]

/-- A category over the affines, with its objects indexed by affines. -/
structure Display where
  Obj : Aff k → Type 1
  Arr : {S T : Aff k} → Obj S → Obj T → Type 1
  id {S} (X : Obj S) : Arr X X
  comp {S T U} {X : Obj S} {Y : Obj T} {Z : Obj U} : Arr X Y → Arr Y Z → Arr X Z
  id_comp {S T} {X : Obj S} {Y : Obj T} (f : Arr X Y) : comp (id X) f = f
  comp_id {S T} {X : Obj S} {Y : Obj T} (f : Arr X Y) : comp f (id Y) = f
  assoc {S T U V} {X : Obj S} {Y : Obj T} {Z : Obj U} {W : Obj V}
    (f : Arr X Y) (g : Arr Y Z) (h : Arr Z W) :
    comp (comp f g) h = comp f (comp g h)
  proj {S T} {X : Obj S} {Y : Obj T} : Arr X Y → (S ⟶ T)
  proj_id {S} (X : Obj S) : proj (id X) = 𝟙 S
  proj_comp {S T U} {X : Obj S} {Y : Obj T} {Z : Obj U}
    (f : Arr X Y) (g : Arr Y Z) : proj (comp f g) = proj f ≫ proj g

namespace Display
variable {k} (D : Display k)

/-- Total category. -/
structure Test where
  base : Aff k
  data : D.Obj base

instance : SmallCategory D.Test where
  Hom X Y := D.Arr X.data Y.data
  id X := D.id X.data
  comp := D.comp
  id_comp := D.id_comp
  comp_id := D.comp_id
  assoc := D.assoc

end Display

variable {k} {D E E' : Display k} {X Y Z : D.Test}

/-- Underlying affine map of a morphism of tests. -/
def baseMap (f : X ⟶ Y) : X.base ⟶ Y.base := D.proj f

@[simp] theorem baseMap_id (X : D.Test) : baseMap (𝟙 X) = 𝟙 _ := D.proj_id X.data

@[simp] theorem baseMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    baseMap (f ≫ g) = baseMap f ≫ baseMap g := D.proj_comp f g

/-- Projection to affines. -/
def Display.baseFunctor (D : Display k) : D.Test ⥤ Aff k where
  obj := Display.Test.base
  map := baseMap
  map_id := baseMap_id
  map_comp := baseMap_comp

/-- A Cartesian arrow for the projection to affines. -/
def Cartesian (f : X ⟶ Y) : Prop :=
  ∀ ⦃Z : D.Test⦄ (g : Z ⟶ Y) (p : Z.base ⟶ X.base), baseMap g = p ≫ baseMap f →
    ∃! h : Z ⟶ X, h ≫ f = g ∧ baseMap h = p

/-- Existence of a Cartesian lift. -/
def HasLift (Y : D.Test) {S : Aff k} (p : S ⟶ Y.base) : Prop :=
  ∃ (x : D.Obj S) (f : Display.Test.mk S x ⟶ Y), Cartesian f ∧ baseMap f = p

/-- Flat affine maps lift. -/
class IsSite (D : Display k) : Prop where
  hasLift (Y : D.Test) {S : Aff k} (p : S ⟶ Y.base) : IsFlatMap p → HasLift Y p

/-- Category fibered in groupoids over affine tests. -/
class IsPrest (D : Display k) : Prop where
  cartesian {X Y : D.Test} (f : X ⟶ Y) : Cartesian f
  hasLift (Y : D.Test) {S : Aff k} (p : S ⟶ Y.base) : HasLift Y p

instance (priority := low) [IsPrest D] : IsSite D where
  hasLift Y _ p _ := IsPrest.hasLift Y p

/-- Functor over affines. -/
structure DisplayMap (D E : Display k) where
  data (X : D.Test) : E.Obj X.base
  map' {X Y : D.Test} (f : X ⟶ Y) :
    (⟨_, data X⟩ : E.Test) ⟶ (⟨_, data Y⟩ : E.Test)
  map_id' (X : D.Test) : map' (𝟙 X) = 𝟙 _
  map_comp' {X Y Z : D.Test} (f : X ⟶ Y) (g : Y ⟶ Z) : map' (f ≫ g) = map' f ≫ map' g
  base_map' {X Y : D.Test} (f : X ⟶ Y) : baseMap (map' f) = baseMap f

namespace DisplayMap
variable (F : DisplayMap D E)

/-- Image test. -/
abbrev obj (X : D.Test) : E.Test := ⟨X.base, F.data X⟩

@[simp] theorem obj_base (X : D.Test) : (F.obj X).base = X.base := rfl

/-- Map on arrows. -/
abbrev map (f : X ⟶ Y) : F.obj X ⟶ F.obj Y := F.map' f

@[simp] theorem map_id (X : D.Test) : F.map (𝟙 X) = 𝟙 _ := F.map_id' X

@[simp] theorem map_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    F.map (f ≫ g) = F.map f ≫ F.map g := F.map_comp' f g

@[simp] theorem base_map (f : X ⟶ Y) : baseMap (F.map f) = baseMap f := F.base_map' f

/-- Functor of tests. -/
def functor : D.Test ⥤ E.Test where
  obj := F.obj
  map := F.map
  map_id := F.map_id
  map_comp := F.map_comp

/-- Identity. -/
def id (D : Display k) : DisplayMap D D where
  data := Display.Test.data
  map' f := f
  map_id' _ := rfl
  map_comp' _ _ := rfl
  base_map' _ := rfl

/-- Composition (diagrammatic order). -/
def comp (G : DisplayMap E E') : DisplayMap D E' where
  data X := G.data (F.obj X)
  map' f := G.map (F.map f)
  map_id' _ := by simp
  map_comp' _ _ := by simp
  base_map' f := (G.base_map _).trans (F.base_map _)

end DisplayMap

/-- Map preserving base change on flat arrows. -/
class IsSiteMap (F : DisplayMap D E) : Prop where
  cartesian {X Y : D.Test} {f : X ⟶ Y} :
    IsFlatMap (baseMap f) → Cartesian f → Cartesian (F.map f)

instance (priority := low) (F : DisplayMap D E) [IsPrest E] : IsSiteMap F where
  cartesian _ _ := IsPrest.cartesian _

end OAI.NumberTheory.Langlands.FundamentalCurve.Sites
