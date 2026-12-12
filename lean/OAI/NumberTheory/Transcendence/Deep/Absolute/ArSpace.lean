module

public import OAI.NumberTheory.Transcendence.Geo.Point.SFT
public import OAI.NumberTheory.Transcendence.Deep.Primitive.ValPair
import Mathlib.AlgebraicGeometry.Noetherian

/-! Arithmetic structure pairs X → Spec B on schemes over k. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Deep

open AlgebraicGeometry CategoryTheory

variable {B k : Type} [CommRing B] [Field k]

@[implicit_reducible]
def arSpace (ι : B →+* k) : SchFT k ⥤ PairScheme where
  obj X := ⟨X.X, Sp B, X.π ≫ Sp.map ι⟩
  map f := ⟨f.hom, 𝟙 _, (f.over_assoc (Sp.map ι)).trans (Category.comp_id _).symm⟩
  map_id _ := Arrow.hom_ext _ _ rfl rfl
  map_comp _ _ := Arrow.hom_ext _ _ rfl (Category.id_comp _).symm

namespace arSpace

variable (ι : B →+* k)

lemma hom (X) : ((arSpace ι).obj X).hom = X.π ≫ Sp.map ι := rfl

lemma left {X Y} (f : X ⟶ Y) : ((arSpace ι).map f).left = f.hom := rfl

lemma right {X Y} (f : X ⟶ Y) : ((arSpace ι).map f).right = 𝟙 (Sp B) := rfl

private lemma lfp (X : SchFT k) : LocallyOfFinitePresentation X.π :=
  LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance

lemma map_pairLFP {X Y} (f : X ⟶ Y) : pairLFP ((arSpace ι).map f) := by
  change LocallyOfFinitePresentation f.hom ∧ LocallyOfFinitePresentation (𝟙 (Sp B))
  have : LocallyOfFinitePresentation (f.hom ≫ Y.π) := f.over.symm ▸ lfp X
  exact ⟨LocallyOfFinitePresentation.of_comp _ Y.π, inferInstance⟩

abbrev base : PairScheme := ⟨Sp k, Sp B, Sp.map ι⟩

@[implicit_reducible]
def toBase (X : SchFT k) : (arSpace ι).obj X ⟶ base ι :=
  ⟨X.π, 𝟙 _, (Category.comp_id _).symm⟩

lemma toBase_left (X) : (toBase ι X).left = X.π := rfl

lemma toBase_right (X) : (toBase ι X).right = 𝟙 (Sp B) := rfl

lemma map_toBase {X Y} (f : X ⟶ Y) : (arSpace ι).map f ≫ toBase ι Y = toBase ι X :=
  Arrow.hom_ext _ _ f.over (Category.id_comp _)

lemma toBase_pairLFP (X) : pairLFP (toBase ι X) :=
  ⟨lfp X, (inferInstance : LocallyOfFinitePresentation (𝟙 (Sp B)))⟩

lemma leftFunc : arSpace ι ⋙ Arrow.leftFunc = SFT.forget (Sp k) := rfl

lemma rightFunc : arSpace ι ⋙ Arrow.rightFunc = (Functor.const _).obj (Sp B) := rfl

end arSpace
end OAI.NumberTheory.Transcendence.Deep
