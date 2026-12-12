module

public import OAI.NumberTheory.Transcendence.Geo.Log.Naive
public import OAI.NumberTheory.Transcendence.Deep.Frob.LocOmega
import OAI.NumberTheory.Transcendence.Geo.Log.FormsBC

/-! # Strict open immersions -/

public section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory AlgebraicGeometry Function

private lemma loc {R S : Type} [CommRing R] [CommRing S] {f : R →+* S} (h : Bijective f) :
    letI := f.toAlgebra
    IsLocalization (⊥ : Submonoid R) S := by
  let := f.toAlgebra
  exact IsLocalization.of_le_isUnit_of_bijective (by simp [Algebra.algebraMapSubmonoid]) h

lemma LogSch.Hom.bijective_stalkMap'_ring {S T : LogSch} (u : S ⟶ T) [IsOpenImmersion u.hom]
    (x : S.X) (y : T.X) (h : u.hom x = y) : Bijective (u.stalkMap' x y h).ring := by
  subst h
  exact ConcreteCategory.bijective_of_isIso (u.hom.stalkMap x)

namespace LogFam.Map

variable {S : LogSch} {A B : LogFam S} (f : A ⟶ B) [IsOpenImmersion f.hom.hom]

lemma omegaBC_open (h : f.hom.IsStrict) (x : A.X) :
    (B.diff.stalk (f.hom.hom x)).OmegaBC (A.diff.stalk x)
      (f.hom.stalkMap x).log := by
  have : IsOpenImmersion (𝟙 S : S ⟶ S).hom := inferInstanceAs (IsOpenImmersion (𝟙 S.X))
  exact .of_pl (f.w_stalk x) (.of_localization (congrArg PLRing.Hom.ring (f.w_stalk x)) _ _
      (loc ((𝟙 S : S ⟶ S).bijective_stalkMap'_ring ..))
      (loc (f.hom.bijective_stalkMap'_ring x _ rfl)))
    ((LogSch.Hom.IsStrict.id S).stalkMap' ..) (h x)

lemma bijective_stalk_open (h : f.hom.IsStrict) (x : A.X) (i : ℤ) :
    Bijective (DiffSpace.deRham.data.move f.space |>.app x |>.f i) :=
  ((f.omegaBC_open h x).piece i).bijective (f.hom.bijective_stalkMap'_ring x _ rfl)

end LogFam.Map

namespace Geo

lemma naive_bijective_stalk_open {K : Type} [CommRing K] {X Y : SchFT K}
    (f : X ⟶ Y) [IsOpenImmersion f.hom] (x : X.X) (i : ℤ) :
    Bijective (((DiffSpace.deRham.coeffs (naiveSpaces K)).move f).app x |>.f i) :=
  @LogFam.Map.bijective_stalk_open _ _ _ ((LogFam.ofSFT (Sp K)).map f)
    (inferInstanceAs (IsOpenImmersion f.hom)) (LogSch.unitsMap_strict _) x i

end Geo

end OAI.NumberTheory.Transcendence
