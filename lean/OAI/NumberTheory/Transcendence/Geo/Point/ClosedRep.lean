module

public import OAI.NumberTheory.Transcendence.Geo.Point.Sub
public import OAI.NumberTheory.Transcendence.Geo.Point.Limits
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-! # Realizing closed subsets as ranges in SFT
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace AlgebraicGeometry.SFT

open Set Scheme.IdealSheafData

universe u

variable {S : Scheme.{u}} {X Y Z W : SFT S}

lemma range_hom_of_isPullback {a : W ⟶ X} {b : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (h : IsPullback a b f g) : range a.hom = f.hom ⁻¹' range g.hom := by
  have H := isPullback_hom h
  rw [← Scheme.Pullback.range_fst, ← H.isoPullback_inv_fst]
  exact (H.isoPullback.inv.surjective.range_comp a.hom).symm

lemma exists_closedRep {B : Set X.X} (h : IsClosed B) :
    ∃ (R : SFT S) (b : R ⟶ X), IsClosedImmersion b.hom ∧ range b.hom = B := by
  refine ⟨_, X.closedImm (vanishingIdeal ⟨B,h⟩), inferInstance, ?_⟩
  rw [closedImm_hom, range_subschemeι, coe_support_vanishingIdeal]
  rfl

lemma exists_closedRep_inside (j : Y ⟶ X) [IsClosedImmersion j.hom]
    {B : Set X.X} (h : IsClosed B) (hB : B ⊆ range j.hom) :
    ∃ (R : SFT S) (c : R ⟶ Y), IsClosedImmersion (c ≫ j).hom ∧ range (c ≫ j).hom = B := by
  obtain ⟨R,c,hc,hr⟩ := exists_closedRep (h.preimage j.hom.continuous)
  refine ⟨R,c,?_,?_⟩
  · rw [comp_hom]
    infer_instance
  · change range (j.hom ∘ c.hom) = B
    rw [range_comp, hr, image_preimage_eq_of_subset hB]

end AlgebraicGeometry.SFT
