module

public import OAI.NumberTheory.Transcendence.Geo.Simplicial.Basic
public import OAI.NumberTheory.Transcendence.MixedTate.KTheory.ExactBiprod
public import Mathlib.CategoryTheory.Core

/-!
# Additivity on core homology

Predicates used to express that a map from rational homology of the core
exhibits its target as the quotient by biproduct relations.
-/

@[expose] public section

open CategoryTheory

namespace OAI.NumberTheory.Transcendence.MixedTate.KTheory

open SC
universe u

variable {C : Type u} [SmallCategory C] [Preadditive C]
  {V : Type u} [AddCommGroup V] {i : ℤ}

/-- Satisfies biproduct relations. -/
def IsAdditive (f : (bar (Core C)).H i →+ V) : Prop :=
  ∀ {J : Type u} [Groupoid.{u} J] {F G H : J ⥤ C}, BiprodData F G H →
    ∀ x : (bar J).H i,
    f ((barMap (Core.functorToCore H)).H i x) =
      f ((barMap (Core.functorToCore F)).H i x) + f ((barMap (Core.functorToCore G)).H i x)

/-- Universal rational quotient by biproduct relations.
As the coefficients are rational we can just use additive maps here. -/
structure IsUniversal [Module ℚ V] (f : (bar (Core C)).H i →+ V) : Prop where
  additive : IsAdditive f
  surjective : Function.Surjective f
  desc {W : Type u} [AddCommGroup W] [Module ℚ W] (g : (bar (Core C)).H i →+ W) :
    IsAdditive g → ∃ h : V →+ W, ∀ x, h (f x) = g x

end OAI.NumberTheory.Transcendence.MixedTate.KTheory
