module

public import OAI.NumberTheory.Transcendence.Geo.Betti.Cross
public import OAI.NumberTheory.Transcendence.Geo.Betti.Wrapper
public import OAI.NumberTheory.Transcendence.MixedTate.Cell.CrossCone
public import OAI.NumberTheory.Transcendence.MixedTate.Cell.SFT

/-! # Betti Künneth maps -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory MonoidalCategory

namespace OAI.NumberTheory.Transcendence.Cell

variable {C : Type*} [Category* C] [CartesianMonoidalCategory C]
  (F : C ⥤ TopCat.{0}) (R : Type) [CommRing R]
  {X Y Z : Cell C} {i j k : ℤ}

def crossS (h : i+j=k) :
    X.HS F R i →ₗ[R] Y.HS F R j →ₗ[R] (X ⊗ Y).HS F R k :=
  ((Betti.cross F R).cell X Y).HLinear (Betti.cross_bilinear F).cell h

lemma crossS_apply (h : i+j=k) (x : X.HS F R i) (y : Y.HS F R j) :
    crossS F R h x y = ((Betti.cross F R).cell X Y).H h x y := rfl

lemma pullS_crossS {X' Y' : Cell C} (f : X ⟶ X') (g : Y ⟶ Y')
    (h : i+j=k) (x : X'.HS F R i) (y : Y'.HS F R j) :
    pullS F R k (f ⊗ₘ g) (crossS F R h x y) =
      crossS F R h (pullS F R i f x) (pullS F R j g y) :=
  ((Betti.cross F R).cell_naturality f g).H h x y

lemma postS_crossS {S : Type} [CommRing S] (f : R →+* S)
    (h : i+j=k) (x : X.HS F R i) (y : Y.HS F R j) :
    (X ⊗ Y).postS F k f.toAddMonoidHom (crossS F R h x y) =
      crossS F S h (X.postS F i f.toAddMonoidHom x) (Y.postS F j f.toAddMonoidHom y) :=
  (Betti.cross_post F f).cell.H h x y

lemma coeffS_crossS {S : Type} [CommRing S] (f : R →+* S)
    (h : i+j=k) (x : X.HS F R i) (y : Y.HS F R j) :
    (X ⊗ Y).coeffS F k f (crossS F R h x y) =
      crossS F S h (X.coeffS F i f x) (Y.coeffS F j f y) :=
  postS_crossS F R f h x y

lemma natS_crossS {G : C ⥤ TopCat.{0}} (τ : F ⟶ G)
    (h : i+j=k) (x : X.HS G R i) (y : Y.HS G R j) :
    (X ⊗ Y).natS R k τ (crossS G R h x y) =
      crossS F R h (X.natS R i τ x) (Y.natS R j τ y) :=
  (Betti.cross_pull τ).cell.H h x y

lemma crossS_assoc {a b c : ℤ} (ha : i+j=a) (hb : j+k=b) (hc : a+k=c)
    (x : X.HS F R i) (y : Y.HS F R j) (z : Z.HS F R k) :
    crossS F R hc (crossS F R ha x y) z =
      pullS F R c (α_ X Y Z).hom (crossS F R (by omega) x (crossS F R hb y z)) := by
  have h := ((Betti.cross_isAssoc (R := R) F).cell X Y Z).H ha hb hc x y z
  exact h.trans (Cx.Pairing.post_H_apply _ _ _ _ _)

lemma singleS_crossS {A B : C} (h : i+j=k)
    (x : (single A).HS F R i) (y : (single B).HS F R j) :
    singleS F R k (A ⊗ B)
      (pullS F R k (tensorSingleIso (MonoidalCategory.tensor C) A B).inv
        (crossS F R h x y)) =
      Betti.cupH h
        (Betti.pullH R (F.map (CartesianMonoidalCategory.fst A B)).hom i (singleS F R i A x))
        (Betti.pullH R (F.map (CartesianMonoidalCategory.snd A B)).hom j (singleS F R j B y)) := by
  have e := ((Betti.cross F R).cell_single A B).H h x y
  erw [Cx.Hom.comp_H, Betti.cross_app, Cx.Pairing.pre_H_apply] at e
  exact e

def oneS : (𝟙_ (Cell C)).HS F R 0 :=
  (singleS F R 0 (𝟙_ C)).symm (Betti.constClass _ 1)

private lemma oneS_eq : oneS F R =
    ((single (𝟙_ C)).coh (Betti.via F R)).cl
      ((cohSingleIso (Betti.via F R) (𝟙_ C)).inv.f 0 (Betti.aug _ 1)) :=
  (cohSingleIso (Betti.via F R) (𝟙_ C)).inv.H_cl (Betti.cross_isUnit F).cycle

lemma crossS_one_left (x : X.HS F R i) :
    crossS F R (zero_add i) (oneS F R) x = pullS F R i (λ_ X).hom x := by
  rw [oneS_eq]
  exact (Betti.cross_isUnit (R := R) F).cell.leftH X x

lemma crossS_one_right (x : X.HS F R i) :
    crossS F R (add_zero i) x (oneS F R) = pullS F R i (ρ_ X).hom x := by
  rw [oneS_eq]
  exact (Betti.cross_isUnit (R := R) F).cell.rightH X x

variable {s t i' j' k' : ℤ} (h : i+j=k)

lemma shiftS_crossS (a : s+i'=i) (b : t+j'=j) (d : (s+t)+k'=k)
    (x : (X.shift s).HS F R i) (y : (Y.shift t).HS F R j) :
    (X ⊗ Y).shiftS F R d
      (pullS F R k (tensorShift (MonoidalCategory.tensor C) X Y s t).inv
        (crossS F R h x y)) =
      Cx.sign (t*i') • crossS F R (k := k') (by omega) (X.shiftS F R a x) (Y.shiftS F R b y) :=
  (Betti.cross F R).H_cell_shift h a b d x y

lemma shiftS_crossS_left (a : s+i'=i) (d : s+k'=k)
    (x : (X.shift s).HS F R i) (y : Y.HS F R j) :
    (X ⊗ Y).shiftS F R d
      (pullS F R k (tensorShiftLeft (MonoidalCategory.tensor C) X Y s).inv
        (crossS F R h x y)) =
      crossS F R (by omega) (X.shiftS F R a x) y :=
  (Betti.cross F R).H_cell_shiftLeft h a d x y

lemma shiftS_crossS_right (b : t+j'=j) (d : t+k'=k)
    (x : X.HS F R i) (y : (Y.shift t).HS F R j) :
    (X ⊗ Y).shiftS F R d
      (pullS F R k (tensorShiftRight (MonoidalCategory.tensor C) X Y t).inv
        (crossS F R h x y)) =
      Cx.sign (t*i) • crossS F R (k := k') (by omega) x (Y.shiftS F R b y) :=
  (Betti.cross F R).H_cell_shiftRight h b d x y

variable {S : Scheme.{0}}

abbrev crossB {X Y : Cell (SFT S)} (s : S.pt ℂ) (R : Type) [CommRing R]
    (h : i+j=k) :
    X.HB s R i →ₗ[R] Y.HB s R j →ₗ[R] (X ⊗ Y).HB s R k :=
  crossS (SFT.anFunctor s) R h

lemma unitB_oneS (s : S.pt ℂ) :
    unitB s R 1 = oneS (SFT.anFunctor s) R := rfl

end OAI.NumberTheory.Transcendence.Cell
