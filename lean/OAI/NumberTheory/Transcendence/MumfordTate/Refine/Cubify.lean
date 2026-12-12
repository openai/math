module

public import OAI.NumberTheory.Transcendence.MumfordTate.Refine.Cover
public import OAI.NumberTheory.Transcendence.MumfordTate.Refine.BaseChange
public import Mathlib.CategoryTheory.Functor.Currying

/-! # Compatible cubical covers of finite diagrams

Given a finite diagram in a category with pullbacks and covers on its
vertices, construct compatible Cartesian cubes at all the vertices.
First refine the covers as in `Cover`, then take iterated fiber products.
-/

@[expose] public section
noncomputable section
open CategoryTheory Limits

namespace OAI.NumberTheory.Transcendence

variable {ι : Type} {C : Type*} [Category* C]

namespace Cube
variable {J : Type*} [Category* J]
    (F : J × Cube ι ⥤ C)


/-- Restricting to the center. Definitionally the composite
`Prod.sectL J empty ⋙ F`. -/
@[implicit_reducible] def center : J ⥤ C :=
  { (Prod.sectL J empty ⋙ F) with
    obj := fun j ↦ F.obj (j,empty)
    map := fun f ↦ F.map (Prod.mkHom f (𝟙 _)) }

@[simp] lemma center_obj (j : J) : (center F).obj j = F.obj (j,empty) := rfl
@[simp] lemma center_map {j k} (f : j ⟶ k) :
    (center F).map f = F.map (Prod.mkHom f (𝟙 empty)) := rfl

/-- Restricting to a vertex. -/
@[implicit_reducible] def vertex (j : J) : Cube ι ⥤ C :=
  { (Prod.sectR j (Cube ι) ⋙ F) with
    obj := fun a ↦ F.obj (j,a)
    map := fun f ↦ F.map (Prod.mkHom (𝟙 _) f) }

@[simp] lemma vertex_obj (j : J) (a) : (vertex F j).obj a = F.obj (j,a) := rfl
@[simp] lemma vertex_map (j : J) {a b} (f : a ⟶ b) :
    (vertex F j).map f = F.map (Prod.mkHom (𝟙 j) f) := rfl

end Cube
namespace Refine
open Cube
variable {J : Type} [SmallCategory J] [FinCategory J]
    [HasPullbacks C]
    {X : J ⥤ C} {Y : J → C}
    (f : ∀ j, Y j ⟶ X.obj j)

variable (ι)
def cubeOfDiagram := cart (fun _ : ι ↦ refinedMap f)

@[implicit_reducible] def cubify : J × Cube ι ⥤ C :=
  { (Functor.uncurry.obj (cubeOfDiagram ι f).flip) with
    obj := fun x ↦ ((cubeOfDiagram ι f).obj x.2).obj x.1 }

lemma cubify_map {j k : J} {a b : Cube ι} (g : j ⟶ k) (p : a ⟶ b) :
    (cubify ι f).map (Prod.mkHom g p) =
      ((cubeOfDiagram ι f).obj a).map g ≫ ((cubeOfDiagram ι f).map p).app k := rfl

def centerIsoC : center (cubify ι f) ≅ (cubeOfDiagram ι f).obj empty := by
  refine NatIso.ofComponents (fun j ↦ Iso.refl _) ?_
  intro j k g
  rw [center_map, cubify_map]
  simp

def centerIso : center (cubify ι f) ≅ X :=
  centerIsoC ι f ≪≫ cartEmpty (fun _ ↦ refinedMap f)

lemma vertex_map_cubify (j : J) {a b} (p : a ⟶ b) :
    (vertex (cubify ι f) j).map p = ((cubeOfDiagram ι f).map p).app j := by
  rw [vertex_map, cubify_map, CategoryTheory.Functor.map_id, Category.id_comp]

lemma cartesian_cubify (j : J) : IsCartesian (vertex (cubify ι f) j) := by
  intro a b c d ab ac bd cd ha hd
  simp only [vertex_map_cubify]
  have h : IsCartesian (cubeOfDiagram ι f) := cart_isCartesian _
  exact (h ab ac bd cd ha hd).app j

def oneIso (j : J) (i : ι) :
    (cubify ι f).obj (j,one i) ≅ (refined f).obj j :=
  (cartOne (fun _ ↦ refinedMap f) i).app j

set_option backward.isDefEq.respectTransparency false in
lemma leg_oneIso (j : J) (i : ι) :
    leg (vertex (cubify ι f) j) i ≫ (centerIso ι f).hom.app j =
      (oneIso ι f j i).hom ≫ (refinedMap f).app j := by
  have e := NatTrans.congr_app (cart_one_w (fun _ ↦ refinedMap f) i) j
  rw [leg, vertex_map_cubify]
  have k : (centerIsoC ι f).hom.app j = 𝟙 _ := rfl
  simp only [centerIso, Iso.trans_hom, NatTrans.comp_app, k, Category.id_comp]
  exact e

/-- Map to the original cover. -/
def fromOne (j : J) (i : ι) : (cubify ι f).obj (j,one i) ⟶ Y j :=
  (oneIso ι f j i).hom ≫ refinedLeg f j

@[reassoc] lemma fromOne_comm (j : J) (i : ι) :
    fromOne ι f j i ≫ f j =
      leg (vertex (cubify ι f) j) i ≫ (centerIso ι f).hom.app j := by
  rw [leg_oneIso, fromOne, Category.assoc, refined_comm]

variable (P : MorphismProperty C) [P.IsMultiplicative] [P.IsStableUnderBaseChange]

lemma leg_property (j : J) (h : ∀ k : J, (j ⟶ k) → P (f k)) (i : ι) :
    P (leg (vertex (cubify ι f) j) i) := by
  rw [← P.cancel_right_of_respectsIso _ ((centerIso ι f).hom.app j), leg_oneIso,
      P.cancel_left_of_respectsIso]
  exact refined_property f P j h

lemma fromOne_property (j : J) [Subsingleton (j ⟶ j)]
    (h : ∀ k : J, (j ⟶ k) → j ≠ k → P (f k)) (i : ι) :
    P (fromOne ι f j i) := by
  rw [fromOne, P.cancel_left_of_respectsIso]
  exact refinedLeg_property f P j h

lemma vertex_property (j : J) (h : ∀ k : J, (j ⟶ k) → P (f k))
    {a b} (g : a ⟶ b) :
    P ((vertex (cubify ι f) j).map g) :=
  IsCartesian.property P (cartesian_cubify ι f j) g (fun i _ _ ↦ leg_property ι f P j h i)

/-- If covers are trivial (isos) at and below a vertex, refining there
does not change the object. -/
lemma vertex_isIso (j : J) (h : ∀ k : J, (j ⟶ k) → IsIso (f k))
    (a : Cube ι) :
    Nonempty ((cubify ι f).obj (j,a) ≅ X.obj j) := by
  have : IsIso ((vertex (cubify ι f) j).map (stop a)) :=
    vertex_property ι f (MorphismProperty.isomorphisms C) j h (stop a)
  exact ⟨@asIso _ _ _ _ _ this ≪≫ (centerIso ι f).app j⟩

/-- In particular above vertices just above the ones with trivial
covers, the singleton vertex is unchanged from the original cover. -/
lemma one_isIso (j : J) [Subsingleton (j ⟶ j)]
    (h : ∀ k : J, (j ⟶ k) → j ≠ k → IsIso (f k)) (i : ι) :
    Nonempty ((cubify ι f).obj (j,one i) ≅ Y j) := by
  have : IsIso (fromOne ι f j i) :=
    fromOne_property ι f (MorphismProperty.isomorphisms C) j h i
  exact ⟨asIso (fromOne ι f j i)⟩

end Refine
end OAI.NumberTheory.Transcendence
