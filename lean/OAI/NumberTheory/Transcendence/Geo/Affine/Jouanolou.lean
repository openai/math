module

public import OAI.NumberTheory.Transcendence.Geo.Affine.Ambient
public import OAI.NumberTheory.Transcendence.Geo.Affine.WeakOfStrong
import OAI.NumberTheory.Transcendence.Geo.Proj.Jouanolou

/-! # Weak Jouanolou device for affine reduction
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.TopAffine

lemma hasReplacement :
    ∀ {K : Type} [Field K] [CharZero K] (s : K →+* ℂ) (X : SchFT K)
      [IsQuasiProjective X.π], HasReplacement s X := by
  apply hasReplacement_of_bundle
  intro K _ _ X _
  obtain ⟨_,h⟩ := IsQuasiProjective.exists_isAmple X.π
  obtain ⟨_,_,n,ha,-,hp⟩ := h.jouanolou
  exact ⟨_,_,ha,fun x => by obtain ⟨_,hx,e⟩ := hp x; exact ⟨_,hx,n,e⟩⟩

theorem WeakJouanolou.assemblyStep : WeakJouanolou :=
  WeakJouanolou.of_replacement hasReplacement

end OAI.NumberTheory.Transcendence.TopAffine
