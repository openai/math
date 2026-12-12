module

public import OAI.NumberTheory.Transcendence.MixedTate.Cell.Tensor
public import OAI.NumberTheory.Transcendence.Geo.Point.Cart
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic

/-!
# External tensor over a fixed base

Just abbreviations for `Cell.tensor` over an SFT product. We also
supply the cartesian monoidal structure on SFT from the same data.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry

universe u
variable {S : Scheme.{u}}

namespace AlgebraicGeometry.SFT

instance (S : Scheme.{u}) : CartesianMonoidalCategory (SFT S) :=
  { CartesianMonoidalCategory.ofChosenFiniteProducts
      ⟨_, isTerminal S⟩ (fun X Y => ⟨_, prodIsLimit X Y⟩) with
    tensorObj := prod
    tensorHom := prodMap
    tensorUnit := base S
    whiskerLeft := fun X _ _ g => prodMap (𝟙 X) g
    whiskerRight := fun f Y => prodMap f (𝟙 Y)
    fst := fst
    snd := snd
  }

lemma tensor_prod (S : Scheme.{u}) : tensor (SFT S) = prodFunctor S := rfl

instance (S : Scheme.{u}) : BraidedCategory (SFT S) := .ofCartesianMonoidalCategory

/- The following are available for local simplification, if using the
`prod` API as normal form rather than monoidal notation. -/

variable {X Y Z W : SFT S}

lemma tensorObj_prod (X Y : SFT S) : X ⊗ Y = X.prod Y := rfl
lemma tensorHom_prod (f : X ⟶ Y) (g : Z ⟶ W) : f ⊗ₘ g = prodMap f g := rfl
lemma whiskerLeft_prod (X : SFT S) (g : Z ⟶ W) : X ◁ g = prodMap (𝟙 X) g := rfl
lemma whiskerRight_prod (f : X ⟶ Y) (Z : SFT S) : f ▷ Z = prodMap f (𝟙 Z) := rfl
lemma tensorUnit_base (S : Scheme.{u}) : 𝟙_ (SFT S) = base S := rfl
lemma fst_prod (X Y : SFT S) : CartesianMonoidalCategory.fst X Y = fst X Y := rfl
lemma snd_prod (X Y : SFT S) : CartesianMonoidalCategory.snd X Y = snd X Y := rfl
lemma lift_prod (f : X ⟶ Y) (g : X ⟶ Z) :
    CartesianMonoidalCategory.lift f g = pair f g := rfl

lemma leftUnitor_hom_prod (X : SFT S) : (λ_ X).hom = snd (base S) X := rfl
lemma rightUnitor_hom_prod (X : SFT S) : (ρ_ X).hom = fst X (base S) := rfl

lemma assoc_hom_prod (X Y Z : SFT S) :
    (α_ X Y Z).hom =
      pair (fst _ _ ≫ fst X Y) (pair (fst _ _ ≫ snd X Y) (snd (X.prod Y) Z)) := rfl
lemma assoc_inv_prod (X Y Z : SFT S) :
    (α_ X Y Z).inv =
      pair (pair (fst X (Y.prod Z)) (snd _ _ ≫ fst Y Z)) (snd _ _ ≫ snd Y Z) := rfl
lemma braiding_hom_prod (X Y : SFT S) :
    (β_ X Y).hom = pair (snd X Y) (fst X Y) := rfl
lemma braiding_inv_prod (X Y : SFT S) :
    (β_ X Y).inv = pair (snd Y X) (fst Y X) := rfl

end AlgebraicGeometry.SFT

namespace OAI.NumberTheory.Transcendence.Cell

abbrev prodCell (A B : Cell (SFT S)) : Cell (SFT S) :=
  Cell.tensor (SFT.prodFunctor S) A B

abbrev prodMap {A A' B B' : Cell (SFT S)} (f : A ⟶ A') (g : B ⟶ B') :
    A.prodCell B ⟶ A'.prodCell B' :=
  tensorMap (SFT.prodFunctor S) f g

end OAI.NumberTheory.Transcendence.Cell
