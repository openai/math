module

public import OAI.NumberTheory.Langlands.TriCat

/-!
# Central effective arrows

Core definitions for P4.

`RawAction C E`: an exact translation and a natural "relaxation" map from
identity to that translation, for each effective divisor. `Action C E` records
composition laws **up to isomorphism**, commutation and suspension compatibility
(the properties of enhanced actions we use here; not a definition of enhanced
action). On a source category with a display we need only lift the individual
translations and arrows; in particular we need not lift these composition laws.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Collapse
open CategoryTheory
open scoped ZeroObject

universe u v w

structure RawAction (C : TriCat.{u}) (E : Type w) where
  T (d : E) : C ⥤ C
  s (d : E) : 𝟭 C ⟶ T d
  exact (d : E) : TriCat.Exact (T d)

namespace RawAction
variable {C : TriCat.{u}} {E : Type w} (A : RawAction C E)

/-- The map relaxing by `d`. -/
def arrow (d : E) (X : C) : X ⟶ (A.T d).obj X := (A.s d).app X

@[reassoc] theorem naturality (d : E) {X Y : C} (f : X ⟶ Y) :
    f ≫ A.arrow d Y = A.arrow d X ≫ (A.T d).map f :=
  (A.s d).naturality f

end RawAction

/-- The laws used below. The last condition on cones captures the use of
suspension compatibility and self-centrality: if `s` commutes with suspension
and its own translate then it acts square-zero on its cone. -/
structure Action (C : TriCat.{u}) (E : Type w) [AddCommMonoid E]
    extends RawAction C E where
  iso_zero (X : C) : IsIso (toRawAction.arrow 0 X)
  add (d e : E) (X : C) :
    ∃ i : (T (d + e)).obj X ≅ (T e).obj ((T d).obj X),
      toRawAction.arrow (d + e) X ≫ i.hom =
        toRawAction.arrow d X ≫ toRawAction.arrow e ((T d).obj X)
  comm (d e : E) (X : C) :
    ∃ i : (T d).obj ((T e).obj X) ≅ (T e).obj ((T d).obj X),
      toRawAction.arrow d ((T e).obj X) ≫ i.hom = (T e).map (toRawAction.arrow d X)
  susp (d : E) {X Y : C} : C.susp X Y →
    (toRawAction.arrow d X = 0 ↔ toRawAction.arrow d Y = 0)
  cone (d : E) {X Y : C} {g : (T d).obj X ⟶ Y} :
    C.tri (toRawAction.arrow d X) g → toRawAction.arrow (d + d) Y = 0

variable {C : TriCat.{u}} {E : Type w} [AddCommMonoid E]

/-- Lift of individual twists through a display. Think of D as an envelope
and C as the category of representations of the tester. Price data is provided
separately as needed. -/
structure Lift (D : TriCat.{v}) (A : Action C E)
    extends RawAction D E where
  F : D ⥤ C
  exact_F : TriCat.Exact F
  comp (d : E) (X : D) :
    ∃ i : F.obj ((T d).obj X) ≅ (A.T d).obj (F.obj X),
      F.map (toRawAction.arrow d X) ≫ i.hom = A.arrow d (F.obj X)

def Action.liftId (A : Action C E) : Lift C A where
  toRawAction := A.toRawAction
  F := 𝟭 C
  exact_F := by intro _ _ _ _ _ h; exact h
  comp _ _ := ⟨Iso.refl _, Category.comp_id _⟩

variable {D : TriCat.{v}} {A : Action C E} (L : Lift D A)

namespace Lift

/-- An object is killed if the central map vanishes in display. -/
def Kill (d : E) (X : D) : Prop := A.arrow d (L.F.obj X) = 0

/-- Support on d means killing by a positive multiple. -/
def Supported (d : E) (X : D) : Prop := ∃ n : ℕ, 0 < n ∧ L.Kill (n • d) X

end Lift
end OAI.NumberTheory.Langlands.LatticeModifications.Collapse
