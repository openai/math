module

public import OAI.NumberTheory.Transcendence.Lefschetz.HS
public import OAI.NumberTheory.Transcendence.MixedTate.Cell.CohOps
public import OAI.NumberTheory.Transcendence.Geo.Betti.PullH

/-! # Singular cohomology of cells: compatibility with operations

Linear wrappers `Cell.shiftS`, `Cell.singleS`, `Cell.pairS`, `Cell.δS`
(connecting map).
-/

@[expose] public section
noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Transcendence.Cell

open Betti


variable {C D : Type*} [Category* C] [Category* D]
  {X Y : Cell C} {A B : C}
  (F : C ⥤ TopCat.{0}) {G : C ⥤ TopCat.{0}}
  (K : C ⥤ D) (L : D ⥤ TopCat.{0})
  (R : Type) [Ring R] {S : Type} [Ring S] {i j s : ℤ}

section Shift

variable (X)

def shiftS (h : s + j = i) : (X.shift s).HS F R i ≃ₗ[R] X.HS F R j :=
  X.HShiftLinear _ R h

variable (h : s + j = i)

lemma shiftS_apply (x) : X.shiftS F R h x = X.HShift (via F R) h x := rfl

lemma shiftS_symm_apply (x) :
    (X.shiftS F R h).symm x = (X.HShift (via F R) h).symm x := rfl

variable {X}

lemma shiftS_pullS (f : X ⟶ Y) (x) :
    X.shiftS F R h (pullS F R i (shiftMap f s) x) =
      pullS F R j f (Y.shiftS F R h x) :=
  HShift_naturality _ h f x

variable (X)

lemma shiftS_natS (τ : F ⟶ G) (x) :
    X.shiftS F R h ((X.shift s).natS R i τ x) =
      X.natS R j τ (X.shiftS G R h x) :=
  HShift_nat _ h (viaPull R τ) x

lemma shiftS_postS (a : R →+ S) (x) :
    X.shiftS F S h ((X.shift s).postS F i a x) =
      X.postS F j a (X.shiftS F R h x) :=
  HShift_nat _ h (viaPost F a) x

lemma shiftS_zero (x) :
    X.shiftS F R (zero_add i) (pullS F R i X.shiftZeroIso.hom x) = x :=
  HShift_zero _ x

lemma shiftS_mapS_symm (x : (X.shift s).HS (K ⋙ L) R i) :
    (X.map K).shiftS L R h (pullS L R i (X.mapShiftIso K s).inv
      (((X.shift s).mapS K L R i).symm x)) =
      (X.mapS K L R j).symm (X.shiftS (K ⋙ L) R h x) :=
  HShift_along _ K h (Cx.NatX.id (K.op ⋙ via L R)) x

lemma shiftS_add {t k : ℤ} (h' : t + i = k)
    (x : ((X.shift s).shift t).HS F R k) :
    X.shiftS F R (by omega) (pullS F R k (X.shiftAddIso s t).hom x) =
      X.shiftS F R h ((X.shift s).shiftS F R h' x) :=
  HShift_add (s := s) _ h h' x

end Shift

section Single

def singleS (i : ℤ) (A : C) :
    (single A).HS F R i ≃ₗ[R] cohom R (F.obj A) i :=
  ofCxIso R i (cohSingleIso (via F R) A) (cohSingleIso_linear _ R A)

lemma singleS_apply (x) :
    singleS F R i A x = (cohSingleIso (via F R) A).hom.H i x := rfl

lemma singleS_symm_apply (x) :
    (singleS F R i A).symm x = (cohSingleIso (via F R) A).inv.H i x := rfl

lemma singleS_pullS (f : A ⟶ B) (x) :
    singleS F R i A (pullS F R i (singleMap f) x) =
      pullH R (F.map f).hom i (singleS F R i B x) :=
  Cx.square_H_apply (cohSingleIso_naturality (via F R) f) x

lemma singleS_natS (τ : F ⟶ G) (x) :
    singleS F R i A ((single A).natS R i τ x) =
      pullH R (τ.app A).hom i (singleS G R i A x) :=
  Cx.square_H_apply (cohSingleIso_nat _ (viaPull R τ) A) x

lemma singleS_postS (a : R →+ S) (x) :
    singleS F S i A ((single A).postS F i a x) =
      (post (F.obj A) a).H i (singleS F R i A x) :=
  Cx.square_H_apply (cohSingleIso_nat _ (viaPost F a) A) x

lemma singleS_mapS_symm (x : (single A).HS (K ⋙ L) R i) :
    singleS L R i (K.obj A) (pullS L R i (mapSingleIso K A).inv
      (((single A).mapS K L R i).symm x)) = singleS (K ⋙ L) R i A x := by
  have h := Cx.square_H_apply
    (cohSingleIso_along _ K (Cx.NatX.id (K.op ⋙ via L R)) A) x
  rw [Cx.Hom.comp_H, Cx.NatX.id_app, Cx.Hom.id_H] at h
  exact h

end Single

section Cone

/-- Connecting homomorphism in the cone sequence. -/
def δS (f : X ⟶ Y) (h : i+1=j) : X.HS F R i →ₗ[R] (cone f).HS F R j where
  __ := coneδ (via F R) f h
  map_smul' := coneδ_smul _ R f h

lemma δS_apply (f : X ⟶ Y) (h : i+1=j) (x) :
    δS F R f h x = coneδ (via F R) f h x := rfl

lemma δS_eq (f : X ⟶ Y) (h : i+1=j) (x) :
    δS F R f h x = -pullS F R j (πCone f)
      ((X.shiftS F R ((add_comm 1 i).trans h)).symm x) := rfl

lemma exact_δS_pullS (f : X ⟶ Y) (h : i+1=j) :
    Function.Exact (δS F R f h) (pullS F R j (inCone f)) :=
  (coneLES (via F R) f).left h

lemma exact_pullS_pullS (f : X ⟶ Y) (i : ℤ) :
    Function.Exact (pullS F R i (inCone f)) (pullS F R i f) :=
  (coneLES (via F R) f).mid i

lemma exact_pullS_δS (f : X ⟶ Y) (h : i+1=j) :
    Function.Exact (pullS F R i f) (δS F R f h) :=
  (coneLES (via F R) f).right h

lemma δS_pullS {X' Y' : Cell C} (f : X ⟶ Y) (f' : X' ⟶ Y')
    (a : X ⟶ X') (b : Y ⟶ Y') (w) (h : i+1=j) (x) :
    δS F R f h (pullS F R i a x) =
      pullS F R j (coneMap f f' a b w) (δS F R f' h x) :=
  DFunLike.congr_fun ((coneLES_naturality (via F R) f f' a b w).comm_δ h) x

lemma δS_natS (f : X ⟶ Y) (τ : F ⟶ G) (h : i+1=j) (x) :
    δS F R f h (X.natS R i τ x) =
      (cone f).natS R j τ (δS G R f h x) :=
  DFunLike.congr_fun ((coneLES_nat _ f (viaPull R τ)).comm_δ h) x

lemma δS_postS (f : X ⟶ Y) (a : R →+ S) (h : i+1=j) (x) :
    δS F S f h (X.postS F i a x) =
      (cone f).postS F j a (δS F R f h x) :=
  DFunLike.congr_fun ((coneLES_nat _ f (viaPost F a)).comm_δ h) x

lemma δS_mapS_symm (f : X ⟶ Y) (h : i+1=j) (x) :
    δS L R (mapMap K f) h ((X.mapS K L R i).symm x) =
      pullS L R j (mapConeIso K f).inv
        (((cone f).mapS K L R j).symm (δS (K ⋙ L) R f h x)) := by
  have g := (coneLES_along _ K f (Cx.NatX.id (K.op ⋙ via L R))).comm_δ h
  rw [Cx.Hom.comp_H] at g
  exact DFunLike.congr_fun g x

end Cone

section Pair

def pairS (i : ℤ) (f : B ⟶ A) :
    (pair f).HS F R i ≃ₗ[R] relCohom R (F.map f).hom i :=
  ofCxIso R i (cohPairIso (via F R) f) (fun _ _ _ ↦ rfl)

variable (f : B ⟶ A)

lemma pairS_apply (x) : pairS F R i f x = (cohPairIso (via F R) f).hom.H i x := rfl

lemma pairS_symm_apply (x) :
    (pairS F R i f).symm x = (cohPairIso (via F R) f).inv.H i x := rfl

lemma pairS_δS (h : i+1=j) (x) :
    pairS F R j f (δS F R (singleMap f) h x) =
      δH R (F.map f).hom h (singleS F R i B x) :=
  cohPairIso_coneδ (via F R) f h x

lemma πH_pairS (x) :
    πH R (F.map f).hom i (pairS F R i f x) =
      singleS F R i A (pullS F R i (inCone (singleMap f)) x) :=
  Cx.square_H_apply (cohPairIso_π (via F R) f) x

lemma pairS_pullS {A' B' : C} (f' : B' ⟶ A')
    (a : B ⟶ B') (b : A ⟶ A') (w : a ≫ f' = f ≫ b) (x) :
    pairS F R i f (pullS F R i (pairMap f f' a b w) x) =
      relPullH R _ _ (F.map b).hom (F.map a).hom
        (congrArg TopCat.Hom.hom
          (((F.map_comp ..).symm.trans (congrArg F.map w.symm)).trans (F.map_comp ..)))
        i (pairS F R i f' x) :=
  Cx.square_H_apply (cohPairIso_naturality (via F R) f f' a b w) x

lemma pairS_natS (τ : F ⟶ G) (x) :
    pairS F R i f ((pair f).natS R i τ x) =
      relPullH R _ _ (τ.app A).hom (τ.app B).hom (congrArg TopCat.Hom.hom (τ.naturality f))
        i (pairS G R i f x) :=
  Cx.square_H_apply (cohPairIso_nat _ f (viaPull R τ)) x

lemma pairS_postS (a : R →+ S) (x) :
    pairS F S i f ((pair f).postS F i a x) =
      (relPost (F.map f).hom a).H i (pairS F R i f x) :=
  Cx.square_H_apply (cohPairIso_nat _ f (viaPost F a)) x

lemma pairS_mapS_symm (x : (pair f).HS (K ⋙ L) R i) :
    pairS L R i (K.map f) (pullS L R i (mapPairIso K f).inv
      (((pair f).mapS K L R i).symm x)) = pairS (K ⋙ L) R i f x := by
  have h := Cx.square_H_apply
    (cohPairIso_along _ K f (Cx.NatX.id (K.op ⋙ via L R))) x
  simp only [Cx.Hom.comp_H, Cx.NatX.id_app, Cx.fiber.map_id, Cx.Hom.id_H] at h
  exact h

end Pair
end OAI.NumberTheory.Transcendence.Cell
