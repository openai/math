module

public import OAI.NumberTheory.Transcendence.Geo.Point.Sub
import OAI.NumberTheory.Transcendence.Geo.Point.Limits

/-! # Constructible subsets as ranges

For schemes, every constructible subset is the image
of a separated morphism of finite type.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology

namespace OAI.NumberTheory.Transcendence.Effective.Constructible

universe u
variable {X : Scheme.{u}}

/-- Sets that are ranges of SFT morphisms. -/
def Image (s : Set X) : Prop :=
  ∃ Y : SFT X, Set.range Y.π = s

lemma Image.inter {s t : Set X} (hs : Image s) (ht : Image t) : Image (s ∩ t) := by
  obtain ⟨Y,rfl⟩ := hs
  obtain ⟨Z,rfl⟩ := ht
  refine ⟨⟨_,pullback.fst Y.π Z.π ≫ Y.π⟩, ?_⟩
  change Set.range (Y.π ∘ pullback.fst Y.π Z.π) = _
  rw [Set.range_comp, Scheme.Pullback.range_fst, Set.image_preimage_eq_inter_range,
    Set.inter_comm]

open Scheme.IdealSheafData


lemma Image.union {s t : Set X} (hs : Image s) (ht : Image t) : Image (s ∪ t) := by
  obtain ⟨Y,rfl⟩ := hs
  obtain ⟨Z,rfl⟩ := ht
  refine ⟨⟨_,coprod.desc Y.π Z.π⟩, ?_⟩
  have e : Set.range (coprod.inl : Y.X ⟶ Y.X ⨿ Z.X) ∪
      Set.range (coprod.inr : Z.X ⟶ Y.X ⨿ Z.X) = Set.univ :=
    (isCompl_range_inl_inr _ _).sup_eq_top
  rw [← Set.image_univ, ← e, Set.image_union, ← Set.range_comp, ← Set.range_comp]
  change Set.range (coprod.inl ≫ coprod.desc Y.π Z.π) ∪
    Set.range (coprod.inr ≫ coprod.desc Y.π Z.π) = _
  rw [coprod.inl_desc,coprod.inr_desc]

lemma of_closed {s : Set X} (hs : IsClosed s) : Image s := by
  let I := vanishingIdeal (X := X) ⟨s,hs⟩
  have : IsSFT I.subschemeι := {}
  exact ⟨⟨_,I.subschemeι⟩, I.range_subschemeι.trans (coe_support_vanishingIdeal _)⟩

lemma of_open {s : Set X} (hs : IsOpen s) (hr : IsRetrocompact s) : Image s := by
  let U : X.Opens := ⟨s,hs⟩
  have : QuasiCompact U.ι := by
    constructor
    intro V hV h
    apply U.ι.isOpenEmbedding.isInducing.isCompact_iff.mpr
    rw [Set.image_preimage_eq_inter_range,U.range_ι,Set.inter_comm]
    exact hr h hV
  have : IsSFT U.ι := {}
  exact ⟨⟨_,U.ι⟩,U.range_ι⟩

lemma of_constructible {s : Set X} (hs : IsConstructible s) : Image s := by
  suffices Image s ∧ Image sᶜ from this.1
  induction hs using IsConstructible.empty_union_induction with
  | open_retrocompact _ ho hr =>
      exact ⟨of_open ho hr, of_closed ho.isClosed_compl⟩
  | union _ _ _ _ h g =>
      rw [Set.compl_union]
      exact ⟨h.1.union g.1,h.2.inter g.2⟩
  | compl _ _ h =>
      rw [compl_compl]; exact h.symm

lemma exists_range {S : Scheme.{u}} {Y : SFT S} {s : Set Y.X}
    (hs : IsConstructible s) : ∃ (Z : SFT S) (f : Z ⟶ Y), Set.range f.hom = s := by
  obtain ⟨W,h⟩ := of_constructible hs
  exact ⟨⟨_,W.π ≫ Y.π⟩,⟨W.π,rfl⟩,h⟩

end OAI.NumberTheory.Transcendence.Effective.Constructible
