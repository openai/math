module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.FamTame
public import OAI.NumberTheory.Transcendence.Geo.Resolution.Spec
import OAI.NumberTheory.Transcendence.Geo.Resolution.Dimension
import OAI.NumberTheory.Transcendence.Geo.An.Arrow
import OAI.NumberTheory.Transcendence.Geo.Smooth.SNCBasic

/-! # Compactifying to a farm
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.TopAffine
open MumfordTate.M SFT Set

variable {A W : SchFT ℚ}

private def openIso (w : W ⟶ A) [IsOpenImmersion w.hom] : W ≅ A.openSub w.hom.opensRange :=
  isoMk w.hom.isoOpensRange ((w.hom.isoOpensRange_hom_ι_assoc A.π).trans w.over)

lemma exists_farm [Resolution] [IsAffine A.X] [PathConnectedSpace (A.pt ratCx)]
    (w : W ⟶ A) [IsOpenImmersion w.hom]
    {ι : Type} {D : ι → A.X.IdealSheafData} (snc : A.π.SNC D)
    (hw : ∀ x, x ∈ range w.hom ↔ ∀ i, x ∉ (D i).support)
    {r : ℕ} (dim : ∀ x, A.π.rdim x = r+1)
    (lower : 2 ≤ r) :
    ∃ F : Farm, F.r = r ∧ Nonempty (A ≅ F.A) ∧ Nonempty (W ≅ F.X.openSub F.W) := by
  classical
  obtain ⟨M,hp,hyp,H,hH,hs⟩ := Resolution.compactifyAffineExt A.π D snc
  have := IsProjective.isProper M.π
  have : IsSFT M.π := {}
  let X : SchFT ℚ := ⟨M.Y,M.π⟩
  let j : A ⟶ X := ⟨M.j,M.over⟩
  have : IsOpenImmersion j.hom := M.openImm
  have : IsOpenImmersion (w ≫ j).hom := by rw [comp_hom]; infer_instance
  have := snc.finite
  let := Fintype.ofFinite ι
  let e := Fintype.equivFin (ι ⊕ Fin M.n)
  let B := Finset.univ.image (fun i => e (.inr i))
  refine ⟨{ X := X
            U := j.hom.opensRange
            W := (w ≫ j).hom.opensRange
            r := r
            n := Fintype.card (ι ⊕ Fin M.n)
            D := Sum.elim H M.V ∘ e.symm
            isB := B
            projective := hp
            snc := hs.restrict e.symm.injective
            dim := M.rdim_eq dim
            lower := lower
            memU := ?_
            memW := ?_
            hyperplane := hyp
            affine := ?_
            connected := ?_ }, rfl, ⟨openIso j⟩, ⟨openIso (w ≫ j)⟩⟩
  · intro x
    simpa [B] using M.range x
  · have pull (x : A.X) (i) : M.j x ∉ (H i).support ↔ x ∉ (D i).support := by
      rw [← hH, Scheme.IdealSheafData.support_comap]
      rfl
    intro y
    change (∃ z, M.j (w.hom z) = y) ↔ _
    rw [← e.forall_congr_right]
    simp only [Function.comp_apply, Equiv.symm_apply_apply, Sum.forall, Sum.elim_inl,
      Sum.elim_inr]
    rw [← M.range]
    constructor
    · rintro ⟨z,rfl⟩
      exact ⟨fun i => (pull _ i).mpr ((hw _).mp (mem_range_self _) i), mem_range_self _⟩
    · rintro ⟨hv,x,rfl⟩
      obtain ⟨z,rfl⟩ := (hw x).mpr fun i => (pull x i).mp (hv i)
      exact ⟨z,rfl⟩
  · exact IsAffine.of_isIso (openIso j).inv.hom
  · have surj : Function.Surjective ((openIso j).hom.an ratCx) := by
      intro y
      refine ⟨(openIso j).inv.an ratCx y, ?_⟩
      rw [← ContinuousMap.comp_apply, ← comp_an, Iso.inv_hom_id, id_an]
      rfl
    exact surj.pathConnectedSpace (ContinuousMap.continuous _)

end OAI.NumberTheory.Transcendence.TopAffine
