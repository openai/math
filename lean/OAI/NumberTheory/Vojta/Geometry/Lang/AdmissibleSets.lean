module

public import OAI.NumberTheory.Transcendence.Geo.Point.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.RingTheory.Localization.FractionRing

/-!
# Theorem C: admissible sets

For use in the induction on transcendence degree: a common notion of
admissible set of points, comprising the two parts of Theorem C.
-/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace OAI.NumberTheory.Vojta.Geometry.Lang

/-- Either the boundary is empty and P consists of rational points,
or P consists of values of integral points, in the following flexible
sense: we allow a morphism, not necessarily an isomorphism, from the
generic fibre to the complement of the boundary. -/
structure Admissible {K : Type} [Field K] {X : Scheme.{0}}
    (p : X ⟶ Sp K) (D : Set X) (P : Set (Sp K ⟶ X)) : Prop where
  rational : ∀ x ∈ P, x ≫ p = 𝟙 _
  integral : D = ∅ ∨
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra.FiniteType ℤ A)
      (_ : Algebra A K) (_ : IsFractionRing A K)
      (M : Scheme.{0}) (m : M ⟶ Sp A)
      (_ : LocallyOfFiniteType m) (_ : QuasiCompact m)
      (F : Scheme.{0}) (i : F ⟶ M) (v : F ⟶ X),
      IsPullback i (v ≫ p) m (Sp.map (algebraMap A K)) ∧
      (∀ z, v z ∉ D) ∧
      ∀ x ∈ P, ∃ (s : Sp A ⟶ M) (y : Sp K ⟶ F),
        s ≫ m = 𝟙 _ ∧ y ≫ i = Sp.map (algebraMap A K) ≫ s ∧ y ≫ v = x

end OAI.NumberTheory.Vojta.Geometry.Lang
