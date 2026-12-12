module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import OAI.NumberTheory.Transcendence.Geo.Point.Cart

/-! # Stable morphism properties of products in SFT -/

public section

open CategoryTheory

namespace AlgebraicGeometry.SFT

universe u

variable {S : Scheme.{u}} {X Y Z W : SFT S}

lemma isPullback_prodMap_id (f : X ⟶ Y) (Z : SFT S) :
    IsPullback (prodMap f (𝟙 Z)).hom (fst _ _).hom (fst _ _).hom f.hom := by
  refine .of_right ?_ (prodMap_fst_hom ..) (prod_pb Y Z).flip
  simpa using (prod_pb X Z).flip

lemma isPullback_id_prodMap (X : SFT S) (g : Y ⟶ Z) :
    IsPullback (prodMap (𝟙 X) g).hom (snd _ _).hom (snd _ _).hom g.hom := by
  refine .of_right ?_ (prodMap_snd_hom ..) (prod_pb X Z)
  simpa using prod_pb X Y

lemma prodMap_property (P : MorphismProperty Scheme.{u})
    [P.IsStableUnderBaseChange] [P.IsStableUnderComposition]
    (f : X ⟶ Y) (g : Z ⟶ W) (hf : P f.hom) (hg : P g.hom) :
    P (prodMap f g).hom := by
  rw [show prodMap f g = prodMap f (𝟙 _) ≫ prodMap (𝟙 _) g by rw [← prodMap_comp]; simp,
    comp_hom]
  exact P.comp_mem _ _
    (P.of_isPullback (isPullback_prodMap_id ..).flip hf)
    (P.of_isPullback (isPullback_id_prodMap ..).flip hg)

set_option backward.isDefEq.respectTransparency.types false in
instance isClosedImmersion_prodMap (f : X ⟶ Y) (g : Z ⟶ W)
    [IsClosedImmersion f.hom] [IsClosedImmersion g.hom] :
    IsClosedImmersion (prodMap f g).hom :=
  prodMap_property (@IsClosedImmersion) _ _ ‹_› ‹_›

instance isOpenImmersion_prodMap (f : X ⟶ Y) (g : Z ⟶ W)
    [IsOpenImmersion f.hom] [IsOpenImmersion g.hom] :
    IsOpenImmersion (prodMap f g).hom :=
  prodMap_property (@IsOpenImmersion) _ _ ‹_› ‹_›

lemma prod_isAffine (X Y : SFT S) [IsAffine S] [IsAffine X.X] [IsAffine Y.X] :
    IsAffine (X.prod Y).X :=
  inferInstanceAs (IsAffine (Limits.pullback X.π Y.π))

lemma isClosedImmersion_of_comp (f : X ⟶ Y) (g : Y ⟶ Z)
    (h : IsClosedImmersion (f ≫ g).hom) : IsClosedImmersion f.hom := by
  rw [comp_hom] at h
  exact .of_comp _ g.hom

lemma isClosedImmersion_pair_left (f : X ⟶ Y) (g : X ⟶ Z) [IsClosedImmersion f.hom] :
    IsClosedImmersion (pair f g).hom :=
  isClosedImmersion_of_comp _ (fst _ _) (by rwa [pair_fst])

lemma isClosedImmersion_pair_right (f : X ⟶ Y) (g : X ⟶ Z) [IsClosedImmersion g.hom] :
    IsClosedImmersion (pair f g).hom :=
  isClosedImmersion_of_comp _ (snd _ _) (by rwa [pair_snd])

end AlgebraicGeometry.SFT
