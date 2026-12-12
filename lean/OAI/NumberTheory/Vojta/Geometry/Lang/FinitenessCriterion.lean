module

public import OAI.NumberTheory.Vojta.Geometry.Lang.AdmissibleSets
public import OAI.NumberTheory.Vojta.Geometry.Exceptional.LogGeneralType
public import Mathlib.NumberTheory.NumberField.Basic

/-!
# Theorem C: induction statement

A slightly strengthened version of Lang finiteness.
The target need not be geometrically integral or even integral;
we just operate away from `exceptional`. In the proof by induction
on transcendence degree, this will mean we don't need any assumptions
on fibres when specializing.

We also state the input required in the base case (number fields),
to be deduced from Theorem B and Northcott's theorem.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Vojta.Geometry.Lang

def Finiteness (K : Type) [Field K] : Prop :=
  ∀ {X : Scheme.{0}} (p : X ⟶ Sp K) [IsProjective p]
    {D : Set X} (_ : IsClosed D) {P : Set (Sp K ⟶ X)},
    Admissible p D P → (∀ x ∈ P, ∀ z, x z ∉ exceptional p D) → P.Finite

def NumberFieldFiniteness : Prop :=
  ∀ {K : Type} [Field K] [NumberField K]
    {X : Scheme.{0}} (p : X ⟶ Sp K) [IsProjective p]
    [GeometricallyIntegral p] [Nontrivial X]
    {D : Set X} (_ : IsClosed D) (_ : D ≠ Set.univ) (_ : GeomLogGeneral p D)
    {P : Set (Sp K ⟶ X)},
    Admissible p D P → (∀ x ∈ P, ∀ z, x z ∉ exceptional p D) → P.Finite

end OAI.NumberTheory.Vojta.Geometry.Lang
