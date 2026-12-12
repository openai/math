module

public import OAI.NumberTheory.Transcendence.Geo.Blowup.Proper
public import OAI.NumberTheory.Transcendence.Geo.Proj.Ample

/-! # On the blowup, minus exceptional is relatively ample -/

@[expose] public section
noncomputable section

open CategoryTheory Limits OAI.NumberTheory.Transcendence
open scoped nonZeroDivisors

namespace AlgebraicGeometry.Scheme.IdealSheafData.IsBlowup

variable {X Y : Scheme.{0}} {p : Y ⟶ X} {I : X.IdealSheafData}
  {M : Y.Line} {e : Y.Raw}

lemma isVeryAmple [IsAffine X] (h : I.IsBlowup p) (hf : I.FG)
    (hm : M.Reg e) (he : ∀ y, (I.comap p).stalk y = Ideal.span {e y}) :
    M⁻¹.IsVeryAmple p := by
  obtain ⟨n,s,hs,hI⟩ := hf.exists_span_raw
  obtain ⟨g,hg,-⟩ := h.exists_incidence hs hI
  have := h.isClosedImmersion_incidence hs hI hg
  exact ⟨Fin n,inferInstance,g,inferInstance,hg.lineMap_isomorphic hm
    (fun y ↦ (h.isCartier.principal y).of_le_span (he y).le)
    (fun i ↦ by simpa using (hs i).pull p)
    (fun y ↦ (stalk_comap_span hI p y).symm.trans (he y))⟩

lemma isAmple [IsAffine X] (h : I.IsBlowup p) (hf : I.FG)
    (hm : M.Reg e) (he : ∀ y, (I.comap p).stalk y = Ideal.span {e y}) :
    M⁻¹.IsAmple := by
  have := h.proper hf
  obtain ⟨ι,_,g,hg,hl⟩ := (h.isVeryAmple hf hm he).exists_closed
  have : IsAffineHom (prod.snd : X ⨯ PSpace ι ⟶ _) :=
    MorphismProperty.of_isPullback (P := @IsAffineHom)
      (IsPullback.of_hasBinaryProduct' _ _) inferInstance
  have : IsAffineHom g := by rw [← prod.lift_snd p g]; infer_instance
  exact ((PSpace.isAmple_O1 ι).pull_affine g).of_isomorphic hl

lemma isAmple_baseChange (h : I.IsBlowup p) (hf : I.FG)
    (hm : M.Reg e) (he : ∀ y, (I.comap p).stalk y = Ideal.span {e y})
    {A B : Scheme.{0}} [IsAffine A] {p' : B ⟶ A}
    {g : A ⟶ X} {i : B ⟶ Y} (sq : IsPullback i p' p g) [Flat g] :
    (i.lineMap M⁻¹).IsAmple := by
  rw [map_inv]
  refine (h.baseChangeFlat sq).isAmple (hf.comap _) (hm.pull i) (fun b ↦ ?_)
  rw [← comap_comp, ← sq.w, comap_comp, stalk_comap, he,
    Ideal.map_span, Set.image_singleton]
  rfl

lemma isAmple_restrict (h : I.IsBlowup p) (hf : I.FG)
    (hm : M.Reg e) (he : ∀ y, (I.comap p).stalk y = Ideal.span {e y})
    {U : X.Opens} (hu : IsAffineOpen U) :
    ((p ⁻¹ᵁ U).ι.lineMap M⁻¹).IsAmple := by
  have : IsAffine U.toScheme := hu
  exact h.isAmple_baseChange hf hm he (isPullback_morphismRestrict p U).flip

end AlgebraicGeometry.Scheme.IdealSheafData.IsBlowup
