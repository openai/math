module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Nagata.Basic
import OAI.NumberTheory.Transcendence.PeriodRelations.Nagata.Gluing
import OAI.NumberTheory.Transcendence.Geo.Proj.Projective

/-!
# Nagata compactification

Gluing compactifications reduces the theorem to the affine case by induction on quasi-compact opens.
-/

open AlgebraicGeometry CategoryTheory Limits
open AlgebraicGeometry.Scheme IdealSheafData

namespace OAI.NumberTheory.Transcendence.PeriodRelations
namespace Nagata.Gluing

variable {X S : Scheme.{0}} [IsAffine S]

lemma hasCompactification_affine [IsAffine X] (f : X ⟶ S) [LocallyOfFiniteType f] : HasCompactification f := by
  have := IsQuasiProjective.of_affine f
  obtain ⟨ι,_,g,_⟩ := IsQuasiProjective.embedding (f := f)
  let p : S ⨯ PSpace ι ⟶ S := prod.fst
  have := sep p
  let i := prod.lift f g
  exact ⟨_,i.toImage, i.imageι ≫ p, inferInstance,inferInstance, by
    rw [Hom.toImage_imageι_assoc]; exact prod.lift_fst ..⟩

lemma hasCompactification [CompactSpace X] [X.IsSeparated] (f : X ⟶ S) [LocallyOfFiniteType f] :
    HasCompactification f := by
  have h : HasCompactification ((topIso X).hom ≫ f) := by
    refine compact_open_induction_on (P := fun U => HasCompactification (U.ι ≫ f))
      ⊤ isCompact_univ ?_ ?_
    · have : IsAffine ((⊥ : X.Opens) : Scheme) := isAffineOpen_bot _
      exact hasCompactification_affine _
    intro U hu V ih
    have : CompactSpace (U : Scheme) := isCompact_iff_compactSpace.mp hu
    have := sep (U ⊔ V.1).ι
    refine hasCompactification_cover (X.homOfLE (U := U) le_sup_left)
      (X.homOfLE (U := V.1) le_sup_right) ?_ _ ?_ (hasCompactification_affine _)
    · rintro ⟨x,hx|hx⟩
      · exact .inl ⟨⟨x,hx⟩, Subtype.ext (homOfLE_apply _ _)⟩
      exact .inr ⟨⟨x,hx⟩, Subtype.ext (homOfLE_apply _ _)⟩
    rwa [homOfLE_ι_assoc]
  obtain ⟨P,c,π,_,_,e⟩ := h
  exact ⟨_,(topIso X).inv ≫ c,π,inferInstance,inferInstance,
    by rw [Category.assoc,e,Iso.inv_hom_id_assoc]⟩

lemma compactifiable (X : SFT S) : X.Compactifiable := by
  have := compact X.π
  have := sep X.π
  obtain ⟨P,c,π,_,_,e⟩ := hasCompactification X.π
  have : IsSFT π := ⟨⟩
  let Y : SFT S := .mk P π
  have : IsProper Y.π := inferInstanceAs (IsProper π)
  let j : X ⟶ Y := ⟨c,e⟩
  have : IsOpenImmersion j.hom := inferInstanceAs (IsOpenImmersion c)
  exact (SFT.CModel.ofOpen j).compactifiable

end Nagata.Gluing

public theorem Nagata.assemblyStep : Nagata := ⟨Nagata.Gluing.compactifiable⟩

end OAI.NumberTheory.Transcendence.PeriodRelations
