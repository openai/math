module

public import OAI.NumberTheory.Transcendence.Geo.An.Affine
public import OAI.NumberTheory.Transcendence.Geo.An.Soft
import Mathlib.Analysis.Complex.Tietze

/-! # Analytic softness of Zariski locally trivial affine-space bundles
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Hom

open OAI.NumberTheory.Transcendence

variable {X Y : Scheme.{0}}

/-- Zariski locally on target an affine space of finite rank. -/
def LocallyAffineSpace (f : X ⟶ Y) : Prop :=
  ∀ y : Y, ∃ (U : Y.Opens), y ∈ U ∧ ∃ (n : ℕ)
    (e : (f ⁻¹ᵁ U).toScheme ≅ 𝔸(Fin n; U.toScheme)),
    e.hom ≫ (𝔸(Fin n; U.toScheme) ↘ U.toScheme) = f ∣_ U

variable {f : X ⟶ Y}

set_option backward.isDefEq.respectTransparency.types false in
lemma LocallyAffineSpace.smooth (h : f.LocallyAffineSpace) : Smooth f := by
  choose U hy p using h
  apply IsZariskiLocalAtTarget.of_iSup_eq_top (P := @Smooth) U
  · exact top_unique fun y _ => (show U y ≤ iSup U from le_iSup _ y) (hy y)
  · intro y
    obtain ⟨_,e,eq⟩ := p y
    rw [← eq]
    infer_instance

private def homeo (e : X ≅ Y) : X.pt ℂ ≃ₜ Y.pt ℂ where
  toFun := e.hom.pt
  invFun := e.inv.pt
  left_inv _ := by rw [← pt.pt_comp, Iso.hom_inv_id, pt.pt_id]
  right_inv _ := by rw [← pt.pt_comp, Iso.inv_hom_id, pt.pt_id]
  continuous_toFun := e.hom.continuous_pt
  continuous_invFun := e.inv.continuous_pt

lemma soft_pt_patch (U : Y.Opens)
    (h : SoftMap ((f ∣_ U).pt (A := ℂ))) :
    SoftMap (f.pt (A := ℂ)) {x | x.support ∈ U} := by
  have e : Set.range U.ι.pt = {x : Y.pt ℂ | x.support ∈ U} := by
    rw [range_pt_support, U.range_ι]; rfl
  rw [← e]
  refine h.of_open_chart U.ι.isEmbedding_pt (f ⁻¹ᵁ U).ι.isEmbedding_pt
    (fun y => by rw [← pt.pt_comp, ← morphismRestrict_ι, pt.pt_comp]) ?_
  rw [e, range_pt_support, (f ⁻¹ᵁ U).range_ι]
  intro x hx
  exact show f _ ∈ U by rw [← pt.support_pt]; exact hx

lemma soft_pt_local [CompactSpace Y]
    (h : ∀ y, ∃ U : Y.Opens, y ∈ U ∧ SoftMap ((f ∣_ U).pt (A := ℂ))) :
    SoftMap (f.pt (A := ℂ)) := by
  classical
  choose U hy hU using h
  obtain ⟨s,cov⟩ := isCompact_univ.elim_finite_subcover (fun i => (U i : Set Y))
    (fun _ => (U _).isOpen) (fun y _ => Set.mem_iUnion.mpr ⟨y,hy y⟩)
  suffices ∀ t : Finset Y, SoftMap (f.pt (A := ℂ)) (pt.support ⁻¹' (⋃ i ∈ t, (U i : Set Y))) from
    (this s).mono (fun _ _ => cov trivial)
  intro t
  induction t using Finset.induction_on with
  | empty =>
    simp
    exact SoftMap.empty _
  | @insert i t _ ih =>
    rw [Finset.set_biUnion_insert, Set.preimage_union]
    exact SoftMap.union (soft_pt_patch _ (hU i)) ih
      ((U i).isOpen.preimage pt.continuous_support)
      ((isOpen_biUnion fun i _ => (U i).isOpen).preimage pt.continuous_support)

lemma LocallyAffineSpace.soft_pt [CompactSpace Y] (h : f.LocallyAffineSpace) :
    SoftMap (f.pt (A := ℂ)) := by
  apply soft_pt_local
  intro y
  obtain ⟨U,hy,n,e,eq⟩ := h y
  refine ⟨U,hy,SoftMap.of_prod ((homeo e).trans (AffineSpace.ptHomeomorph _ _)) (fun x => ?_)⟩
  rw [← eq, pt.pt_comp]
  rfl

end AlgebraicGeometry.Scheme.Hom
