module

public import OAI.NumberTheory.Langlands.TriCat

/-!
# A lightweight predicate for coproducts in a triangle category
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Probe

universe u v

open CategoryTheory Limits
open scoped ZeroObject

variable {C : TriCat.{u}} {D : TriCat.{v}} {I : Type*} {X : I → C} {S : C}

/-- Witness-independent coproduct condition. -/
structure IsSum (ι : ∀ i, X i ⟶ S) : Prop where
  desc {T : C} (φ : ∀ i, X i ⟶ T) : ∃ f : S ⟶ T, ∀ i, ι i ≫ f = φ i
  ext {T : C} {f g : S ⟶ T} : (∀ i, ι i ≫ f = ι i ≫ g) → f = g

/-- Condition that countable coproducts exist and are preserved under `F`.
For lightweight imports, we package with this an additivity condition
that will be automatic in intended applications. -/
structure NatSumOver (F : C ⥤ D) : Prop where
  sum (X : ℕ → C) : ∃ S : C, ∃ ι : ∀ i, X i ⟶ S,
    IsSum ι ∧ IsSum (X := fun i => F.obj (X i)) (fun i => F.map (ι i))
  sub {X Y : C} (f g : X ⟶ Y) : F.map (f - g) = F.map f - F.map g

end OAI.NumberTheory.Langlands.Probe
