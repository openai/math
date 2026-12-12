module

public import OAI.NumberTheory.Transcendence.Deep.Absolute.ArSky
public import OAI.NumberTheory.Transcendence.Geo.Topos.OverSlice
public import OAI.NumberTheory.Transcendence.Geo.Topos.Slice

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry Function

namespace OAI.NumberTheory.Transcendence.Deep.arSites

variable {B k : Type} [CommRing B] [Field k] {ι : B →+* k}

lemma dataMap_of_isPull (A : Coeffs (arSites ι)) {X Y : SchFT k}
    (f : X ⟶ Y) (hf : (A.map f).IsPull) (p) (i) :
    Bijective ((A.map f).dataMap p i) := by
  have lfp : pairLFP ((arSpace ι).map f) := by
    change LocallyOfFinitePresentation f.hom ∧ LocallyOfFinitePresentation (𝟙 _)
    have := LocallyOfFiniteType.isLocallyNoetherian Y.π
    rw [LocallyOfFinitePresentation.iff_locallyOfFiniteType]
    exact ⟨inferInstance, inferInstance⟩
  exact hf.dataMap_of_slice
    (OverSite.isSlice_tautPiece _ ⟨_, _, lfp⟩) p () i

lemma skyscraper_of_isPull (A : Coeffs.{1,0} (arSites ι))
    (h : ∀ X, (A.map (SFT.toBase X)).IsPull) :
    ArPair.Skyscraper A.Rsections :=
  skyscraper_of_bijective _ fun X => dataMap_of_isPull _ _ (h X)

lemma skyscraper_of_isPull₁ (A : Coeffs.{1,1} (arSites ι))
    (h : ∀ X, (A.map (SFT.toBase X)).IsPull) :
    ArPair.Skyscraper A.Rsections :=
  skyscraper_of_bijective₁ _ fun X => dataMap_of_isPull _ _ (h X)

end OAI.NumberTheory.Transcendence.Deep.arSites
