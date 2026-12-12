module

public import OAI.NumberTheory.Transcendence.Lefschetz.CoeffB
public import OAI.NumberTheory.Transcendence.Geo.An.ConjNat

/-! # Conjugation of Betti cohomology

This is the transport along the homeomorphism of spaces from conjugating
the point; **not** conjugating the coefficients.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Cell

open Betti

variable {S T : Scheme.{0}} (X : Cell (SFT S))
  {s s' : S.pt ℂ} (h : s.conj = s') (R : Type) [Ring R] (i : ℤ)

def conjB (h : s.conj = s') (R : Type) [Ring R] (i : ℤ) :
    X.HB s R i ≃ₗ[R] X.HB s' R i :=
  X.natSIso R i
    ⟨SFT.anConjNat (Scheme.pt.conj_symm h), SFT.anConjNat h,
      SFT.anConjNat_inv _, SFT.anConjNat_inv _⟩

lemma conjB_apply (x) :
    X.conjB h R i x = X.natS R i (SFT.anConjNat (Scheme.pt.conj_symm h)) x := rfl

lemma conjB_symm : (X.conjB h R i).symm = X.conjB (Scheme.pt.conj_symm h) R i := rfl

lemma conjB_conjB (x) :
    X.conjB (Scheme.pt.conj_symm h) R i (X.conjB h R i x) = x :=
  (X.conjB h R i).symm_apply_apply x


section Coeff

variable {R} {A : Type} [Ring A] {B C : Type} [CommRing B] [CommRing C]

lemma postS_conjB (f : R →+ A) (x) :
    X.postS (SFT.anFunctor s') i f (X.conjB h R i x) =
      X.conjB h A i (X.postS (SFT.anFunctor s) i f x) :=
  X.postS_natS i f _ x

lemma coeffB_conjB (f : B →+* C) (x) :
    X.coeffB s' i f (X.conjB h B i x) = X.conjB h C i (X.coeffB s i f x) :=
  X.postS_conjB h i f.toAddMonoidHom x

variable (B C)

lemma castB_conjB [Algebra B C] (x) :
    X.castB s' i B C (X.conjB h B i x) = X.conjB h C i (X.castB s i B C x) :=
  X.coeffB_conjB h i (algebraMap B C) x

end Coeff

variable {X} {Y : Cell (SFT S)}

lemma conjB_pullB (f : X ⟶ Y) (x) :
    X.conjB h R i (pullB s R i f x) = pullB s' R i f (Y.conjB h R i x) :=
  (pullS_natS R i f _ x).symm

lemma Along.conjB_pullB {t t' : T.pt ℂ} {u : S ⟶ T} {Z : Cell (SFT T)}
    (k : t.conj = t') (f : Along X Z u) (hu : u.pt s = t) (hu' : u.pt s' = t') (x) :
    X.conjB h R i (f.pullB R i hu x) = f.pullB R i hu' (Z.conjB k R i x) :=
  f.natS_pullS R i _ _ _ _
    (NatTrans.congr_app (SFT.anConjNat_BC (Scheme.pt.conj_symm h)
      (Scheme.pt.conj_symm k) u hu' hu)) x

lemma singleB_conjB (A : SFT S) (x) :
    singleB s' R i A ((single A).conjB h R i x) =
      pullH R ⟨_, (A.anConj (Scheme.pt.conj_symm h)).continuous⟩ i (singleB s R i A x) :=
  singleS_natS (SFT.anFunctor s') R _ x

lemma conjB_unitB (x) :
    (single (SFT.base S)).conjB h R 0 (unitB s R x) = unitB s' R x := by
  apply (singleB s' R 0 _).injective
  rw [singleB_conjB, singleB_unitB, pullH_constClass, singleB_unitB]

end OAI.NumberTheory.Transcendence.Cell
