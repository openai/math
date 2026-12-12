module

public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap

/-!
# Birational morphisms
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Vojta.Geometry

universe u
variable {X Y : Scheme.{u}}

/-- The morphism identifies dense opens of the source and target. -/
def Birat (f : X ⟶ Y) : Prop :=
  ∃ (U : Scheme.{u}) (i : U ⟶ X),
    IsOpenImmersion i ∧ IsDominant i ∧ IsOpenImmersion (i ≫ f) ∧ IsDominant (i ≫ f)

/-- The largest open subset of the target over which `f` is an isomorphism. -/
def isoLocus (f : X ⟶ Y) : Y.Opens :=
  ⨆ (U : Y.Opens) (_ : IsIso (f ∣_ U)), U

end OAI.NumberTheory.Vojta.Geometry
