module

public import Mathlib.CategoryTheory.Preadditive.Basic

/-!
# Triangle bookkeeping in a homotopy category

P4 makes extensive use of cuts and stability. Much of the reasoning uses the
triangulated structure of a homotopy category, and not all its data (e.g.,
we rarely need to shift a *map*). We isolate the properties needed, both
for reuse and so as not to have to specify data like signs and coherences for
all models. Applications to categories with enhancements require realizing
this structure separately. In particular this file makes no claim to
construct an enhanced category from these data.

Write `C.tri f g` (with `C : TriCat`) for the proposition that the two
maps occur as the first two of a distinguished triangle. For triangles
completely forgetting the maps use `C.ext X Y Z`. Suspension is a relation
`C.susp X Y`. For functors, use `TriCat.Exact F`.
-/

@[expose] public section

universe u v

namespace OAI.NumberTheory.Langlands

open CategoryTheory Limits
open scoped ZeroObject

/-- Category with a triangle predicate. -/
structure TriCat where
  Obj : Type u
  [cat : Category.{0} Obj]
  [preadditive : Preadditive Obj]
  [hasZero : HasZeroObject Obj]
  tri : {X Y Z : Obj} → (X ⟶ Y) → (Y ⟶ Z) → Prop
  comp' {X Y Z} {f : X ⟶ Y} {g : Y ⟶ Z} : tri f g → f ≫ g = 0
  of_iso' {X Y Z X' Y' Z'} {f : X ⟶ Y} {g : Y ⟶ Z} {f' : X' ⟶ Y'} {g' : Y' ⟶ Z'}
    (e : X ≅ X') (d : Y ≅ Y') (c : Z ≅ Z') :
    tri f g → f ≫ d.hom = e.hom ≫ f' → g ≫ c.hom = d.hom ≫ g' → tri f' g'
  iso₁' {X Y Z} {f : X ⟶ Y} {g : Y ⟶ Z} : tri f g → IsZero Z → IsIso f
  iso₂' {X Y Z} {f : X ⟶ Y} {g : Y ⟶ Z} : tri f g → IsZero X → IsIso g
  cone {X Y} (f : X ⟶ Y) : ∃ (Z : Obj) (g : Y ⟶ Z), tri f g
  fiber {Y Z} (g : Y ⟶ Z) : ∃ (X : Obj) (f : X ⟶ Y), tri f g
  susp' {X Y Z W} {f : X ⟶ Y} {g : Y ⟶ Z} {h : Z ⟶ W} :
    tri f g → tri g h → tri (0 : X ⟶ 0) (0 : 0 ⟶ W)
  oct' {X Y Z U V W} {f : X ⟶ Y} {g : Y ⟶ Z} {i : Y ⟶ U} {j : Z ⟶ V} {k : Z ⟶ W} :
    tri f i → tri g k → tri (f ≫ g) j →
      ∃ (a : U ⟶ V) (b : V ⟶ W), tri a b ∧ g ≫ j = i ≫ a ∧ j ≫ b = k
  coct' {X Y Z U V W} {f : X ⟶ Y} {g : Y ⟶ Z} {i : U ⟶ X} {j : V ⟶ X} {k : W ⟶ Y} :
    tri i f → tri k g → tri j (f ≫ g) →
      ∃ (a : U ⟶ V) (b : V ⟶ W), tri a b ∧ a ≫ j = i ∧ j ≫ f = b ≫ k
  split (X Z : Obj) : ∃ (Y : Obj) (f : X ⟶ Y) (g : Y ⟶ Z) (r : Y ⟶ X) (s : Z ⟶ Y),
    tri f g ∧ f ≫ r = 𝟙 X ∧ s ≫ g = 𝟙 Z

namespace TriCat

instance : CoeSort TriCat.{u} (Type u) := ⟨Obj⟩
attribute [instance] cat preadditive hasZero

variable (C : TriCat.{u})

/-- There is a triangle on these objects. -/
def ext (X Y Z : C) : Prop := ∃ f : X ⟶ Y, ∃ g : Y ⟶ Z, C.tri f g

/-- `Y` is a shift of `X` by +1. -/
def susp (X Y : C) : Prop := C.tri (0 : X ⟶ 0) (0 : 0 ⟶ Y)

variable {C} {D : TriCat.{v}}

/-- Preserves triangles. -/
def Exact (F : C ⥤ D) : Prop :=
  ∀ ⦃X Y Z : C⦄ ⦃f : X ⟶ Y⦄ ⦃g : Y ⟶ Z⦄, C.tri f g → D.tri (F.map f) (F.map g)

end TriCat
end OAI.NumberTheory.Langlands
