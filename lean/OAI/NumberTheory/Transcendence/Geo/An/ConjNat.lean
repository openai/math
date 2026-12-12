module

public import OAI.NumberTheory.Transcendence.Geo.An.Conj

/-!
# Conjugation on analytifications as a natural transformation
-/

@[expose] public section
noncomputable section

open CategoryTheory

namespace AlgebraicGeometry.SFT

variable {S T : Scheme.{0}} {s s' : S.pt ℂ} {t t' : T.pt ℂ}

def anConjNat (h : s.conj = s') : anFunctor s ⟶ anFunctor s' where
  app X := TopCat.ofHom ⟨_, (X.anConj h).continuous⟩
  naturality _ _ f := by ext x : 1; exact (f.pt_anConj h x).symm

lemma anConjNat_app (h : s.conj = s') (X : SFT S) (x : X.pt s) :
    (anConjNat h).app X x = X.anConj h x := rfl

lemma anConjNat_inv (h : s.conj = s') :
    anConjNat h ≫ anConjNat (Scheme.pt.conj_symm h) = 𝟙 _ := by
  ext X x : 3
  exact (X.anConj h).symm_apply_apply x

instance (h : s.conj = s') : IsIso (anConjNat h) :=
  ⟨_, anConjNat_inv h, anConjNat_inv (Scheme.pt.conj_symm h)⟩

lemma anConjNat_BC (h : s.conj = s') (k : t.conj = t')
    (u : S ⟶ T) (i : u.pt s = t) (i' : u.pt s' = t') :
    Functor.whiskerLeft (baseChangeFunctor u) (anConjNat h) ≫ anBC u i' =
      anBC u i ≫ anConjNat k := by
  ext Y x : 3
  exact (Y.cart u).hom.anSq_anConj h u (Y.cart u).over i i' k x

end AlgebraicGeometry.SFT
