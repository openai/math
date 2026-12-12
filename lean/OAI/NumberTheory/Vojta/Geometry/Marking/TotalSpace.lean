module

public import OAI.NumberTheory.Vojta.Geometry.Marking.GenericInclusions
public import OAI.NumberTheory.Vojta.Geometry.Exceptional.LogGeneralType

/-!
# Marking the total space

Interface for the construction in “Marking the total space”, Theorem C.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Vojta.Geometry

/-- Let K be the function field of the curve C/k in characteristic zero.
A projective geometrically integral log-general-type pair (X,D) over K
is the generic fibre of a projective geometrically integral log-general-type
pair (Z,B) over k with a map to C. -/
def TotalSpaceMarking : Prop :=
  ∀ {k K : Type} [Field k] [CharZero k] [Field K] [CharZero K]
    {C : Scheme.{0}} [IsIntegral C] (c : C ⟶ Sp k) [IsProjective c]
      [GeometricallyIntegral c] [SmoothOfRelativeDimension 1 c]
    {i : Sp K ⟶ C} (_ : IsGenericInclusion i)
    {X : Scheme.{0}} (p : X ⟶ Sp K) [IsProjective p] [GeometricallyIntegral p]
      {D : Set X} (_ : IsClosed D) (_ : D ≠ Set.univ) (_ : GeomLogGeneral p D),
    ∃ (Z : Scheme.{0}) (π : Z ⟶ C) (j : X ⟶ Z) (B : Set Z),
      IsProjective π ∧ GeometricallyIntegral (π ≫ c) ∧ IsDominant j ∧
      IsPullback j p π i ∧ IsClosed B ∧ B ≠ Set.univ ∧ j ⁻¹' B = D ∧
      GeomLogGeneral (π ≫ c) B

end OAI.NumberTheory.Vojta.Geometry
