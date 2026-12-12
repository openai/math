module

public import OAI.NumberTheory.Transcendence.Geo.Affine.Graph
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

/-! # Merging two affine patches -/

public section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry

universe u

lemma IsFinite.of_comp_surjective {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    [Surjective f] [IsFinite (f ≫ g)] [LocallyOfFiniteType g] [IsSeparated g] :
    IsFinite g := by
  rw [IsFinite.iff_isProper_and_locallyQuasiFinite]
  have : UniversallyClosed g := .of_comp_surjective f _
  refine ⟨{}, .of_finite_preimage_singleton _ fun z => ?_⟩
  rw [← Set.image_preimage_eq (g ⁻¹' {z}) f.surjective]
  exact ((f ≫ g).finite_preimage_singleton z).image _

namespace SFT

variable {S : Scheme.{u}} {X Y Z W : SFT S}

lemma isFinite_of_cover (a : X ⟶ Z) (b : Y ⟶ Z) (f : Z ⟶ W)
    (ha : IsFinite (a ≫ f).hom) (hb : IsFinite (b ≫ f).hom)
    (h : ∀ z : Z.X, z ∈ Set.range a.hom ∨ z ∈ Set.range b.hom) : IsFinite f.hom := by
  have : Surjective (coprod.desc a.hom b.hom) := by
    refine ⟨fun z => ?_⟩
    rcases h z with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · exact ⟨(coprod.inl : _ ⟶ X.X ⨿ Y.X) x, by rw [← Scheme.Hom.comp_apply, coprod.inl_desc]⟩
    · exact ⟨(coprod.inr : _ ⟶ X.X ⨿ Y.X) y, by rw [← Scheme.Hom.comp_apply, coprod.inr_desc]⟩
  have : IsFinite (coprod.desc a.hom b.hom ≫ f.hom) := by
    rw [coprod.desc_comp, ← comp_hom, ← comp_hom]
    infer_instance
  exact .of_comp_surjective (coprod.desc a.hom b.hom) _

/-- Merging patches by a thickened union. Suppose `A` and `B` are two affine schemes over `X`,
with closed embeddings in affine spaces `P` and `Q` respectively. Then `A × Q` and `P × B`
both fit inside a closed affine subscheme of `X × (P × Q)`. -/
lemma exists_affine_merge [IsAffine S]
    {A B P Q : SFT S} (f : A ⟶ X) (g : B ⟶ X)
    (i : A ⟶ P) (j : B ⟶ Q) [IsClosedImmersion i.hom] [IsClosedImmersion j.hom]
    [IsAffine P.X] [IsAffine Q.X] :
    ∃ (W : SFT S) (k : W ⟶ X.prod (P.prod Q))
      (a : A.prod Q ⟶ W) (b : P.prod B ⟶ W),
      IsAffine W.X ∧ IsClosedImmersion k.hom ∧
      a ≫ k = pair (fst _ _ ≫ f) (prodMap i (𝟙 Q)) ∧
      b ≫ k = pair (snd _ _ ≫ g) (prodMap (𝟙 P) j) := by
  let r := pair (fst _ _ ≫ f) (prodMap i (𝟙 Q))
  let s := pair (snd _ _ ≫ g) (prodMap (𝟙 P) j)
  have : IsClosedImmersion r.hom := isClosedImmersion_pair_right _ _
  have : IsClosedImmersion s.hom := isClosedImmersion_pair_right _ _
  obtain ⟨W, a, b, k, hk, ha, hb, hc⟩ := exists_union r s
  refine ⟨W, k, a, b, ?_, hk, ha, hb⟩
  have : IsAffine (P.prod Q).X := prod_isAffine _ _
  have : IsFinite (k ≫ snd _ _).hom := by
    refine isFinite_of_cover a b _ ?_ ?_ hc
    · rw [← Category.assoc, ha, pair_snd]
      infer_instance
    · rw [← Category.assoc, hb, pair_snd]
      infer_instance
  exact isAffine_of_isAffineHom (k ≫ snd _ _).hom

end SFT

end AlgebraicGeometry
