module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic

/-!
# Explicit cartesian comparison isomorphisms

Helpers for the `Functor.Monoidal` structures that are used to
transport cell tensors, with control on definitional equality.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory Category MonoidalCategory CartesianMonoidalCategory
open CategoryTheory.Functor
open CategoryTheory.Functor.OplaxMonoidal

variable {C D : Type*} [Category* C] [Category* D]
    [CartesianMonoidalCategory C] [CartesianMonoidalCategory D] (F : C ⥤ D)

/-- Construct a monoidal instance with specified unit and product isos. -/
@[implicit_reducible] def cartesianMonoidalMk (u : F.obj (𝟙_ C) ≅ 𝟙_ D)
    (p : ∀ X Y : C, F.obj (X ⊗ Y) ≅ F.obj X ⊗ F.obj Y)
    (hp : ∀ X Y, (p X Y).hom ≫ fst _ _ = F.map (fst X Y))
    (hq : ∀ X Y, (p X Y).hom ≫ snd _ _ = F.map (snd X Y)) : F.Monoidal := by
  letI : F.OplaxMonoidal := .ofChosenFiniteProducts F
  have e X Y : (p X Y).hom = δ F X Y :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp [hp]) (by simp [hq])
  have b : u.hom = η F := toUnit_unique ..
  refine { (CoreMonoidal.toMonoidal (F := F)
      (.mk' u.symm (fun X Y => (p X Y).symm) ?_ ?_ ?_ ?_ ?_)) with
    η := u.hom
    ε := u.inv
    δ := fun X Y => (p X Y).hom
    μ := fun X Y => (p X Y).inv }
  all_goals
    intros
    simp [e,b]

@[implicit_reducible] def cartesianBraided [BraidedCategory C] [BraidedCategory D]
    [F.Monoidal] : F.Braided where
  braided X Y := by
    apply (cancel_mono (δ F Y X)).mp
    apply CartesianMonoidalCategory.hom_ext
    all_goals simp [← F.map_comp]

end OAI.NumberTheory.Transcendence
