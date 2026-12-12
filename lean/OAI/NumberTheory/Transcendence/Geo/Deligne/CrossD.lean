module

public import OAI.NumberTheory.Transcendence.Geo.Deligne.Period
public import OAI.NumberTheory.Transcendence.Geo.Deligne.ExtendDGA
public import OAI.NumberTheory.Transcendence.Geo.Log.Pairing
public import OAI.NumberTheory.Transcendence.Geo.Along.Cross

/-!
# Products in algebraic de Rham cohomology
-/

@[expose] public section
noncomputable section

open CategoryTheory Opposite AlgebraicGeometry MonoidalCategory

namespace OAI.NumberTheory.Transcendence

open DiffSpace

attribute [local irreducible]
  derived sections into cup sectionCup
  LogFam.space LogFam.Map.space LogFam.spaceScalar
  Geo.naivePairing Geo.Nunit
attribute [local implicit_reducible] SFT.baseChangeFunctor

variable {K L : Type} [Field K] [Field L] {σ : K →+* L}

namespace Geo
open Deligne

section

attribute [local instance] Cx.ScalarF.comp'
attribute [local implicit_reducible] SnPair.openF SnPair.baseChangeFunctor
attribute [local semireducible] dR dRScalar dRunit dRbase
attribute [local implicit_reducible] dR dRScalar

variable (K) in
def dRcup : Cx.PairingF (dR K) (dR K) (dR K) :=
  extendPair (restrictPair (Ncup K))

variable (K) in
lemma dRcup_bilinear : (dRcup K).Bilinear K :=
  extendPair_bilinear (p := restrictPair (Ncup K)) fun _ => Ncup_bilinear _ _


variable (K) in
lemma dRcup_unit :
    (Ncup K).Maps (dRcup K) (dRunit K) (dRunit K) (dRunit K) :=
  extendPair_fullUnit (Ncup K)

lemma dRcup_base (σ : K →+* L) :
    (dRcup K).Maps ((dRcup L).whisker (SFT.baseChangeFunctor (Sp.map σ)).op)
      (dRbase σ) (dRbase σ) (dRbase σ) :=
  extendPair_mapsOver (p := restrictPair (Ncup K)) (q := restrictPair (Ncup L))
    (a := restrictOver (Nbase σ)) (b := restrictOver (Nbase σ)) (c := restrictOver (Nbase σ))
    fun _ => Ncup_base σ _

lemma dRcup_dga (X : SchFT K) :
    ((dRcup K).app (op X)).DGA ((dRconst X).f 0 (Cx.single.mk 0 1)) :=
  extendPair_dga_full Ncup_dga (fun f => congrArg (fun a => Cx.Hom.f a 0 _)
    (Nunit_naturality f)) X

end

attribute [irreducible] dRcup

variable (K) in
lemma dRcup_forms :
    (NΓcup K).Maps (dRcup K) (dRforms K) (dRforms K) (dRforms K) :=
  fun X => (dRcup_unit K X).comp (Ncup_into K X)

lemma dRcup_const (X : SchFT K) :
    (Cx.single.mul K).Maps ((dRcup K).app (op X)) (dRconst X) (dRconst X) (dRconst X) :=
  (dRcup_unit K (op X)).comp (Ncup_unit X)

end Geo


namespace Cell
open Geo

variable {X Y Z : Cell (SchFT K)} {i j k : ℤ}

def crossD (h : i+j=k) :
    X.HD i →ₗ[K] Y.HD j →ₗ[K] (X ⊗ Y).HD k :=
  ((dRcup K).cross.cell X Y).HLinear (dRcup_bilinear K).cross.cell h

lemma crossD_apply (h : i+j=k) (x : X.HD i) (y : Y.HD j) :
    crossD h x y = ((dRcup K).cross.cell X Y).H h x y := rfl

lemma pullD_crossD {X' Y' : Cell (SchFT K)} (f : X ⟶ X') (g : Y ⟶ Y')
    (h : i+j=k) (x : X'.HD i) (y : Y'.HD j) :
    pullD k (f ⊗ₘ g) (crossD h x y) = crossD h (pullD i f x) (pullD j g y) :=
  ((dRcup K).cross.cell_naturality f g).H h x y

lemma Along.pullD_crossD {A B : Cell (SchFT L)}
    (f : Along A X (Sp.map σ)) (g : Along B Y (Sp.map σ))
    (h : i+j=k) (x : X.HD i) (y : Y.HD j) :
    (f.prod g).pullD k (crossD h x y) = crossD h (f.pullD i x) (g.pullD j y) :=
  ((dRcup_base σ).along_cross f g).H h x y

lemma crossD_fromN (h : i+j=k) (x : (X.coh (N K)).H i) (y : (Y.coh (N K)).H j) :
    crossD h (X.fromN i x) (Y.fromN j y) =
      (X ⊗ Y).fromN k (((Ncup K).cross.cell X Y).H h x y) :=
  ((dRcup_unit K).cross.cell.H h x y).symm

lemma crossD_fromForms (h : i+j=k) (x : (X.coh (NΓ K)).H i) (y : (Y.coh (NΓ K)).H j) :
    crossD h (X.fromForms i x) (Y.fromForms j y) =
      (X ⊗ Y).fromForms k (((NΓcup K).cross.cell X Y).H h x y) :=
  ((dRcup_forms K).cross.cell.H h x y).symm

lemma crossD_assoc {a b c : ℤ} (ha : i+j=a) (hb : j+k=b) (hc : a+k=c)
    (x : X.HD i) (y : Y.HD j) (z : Z.HD k) :
    crossD hc (crossD ha x y) z =
      pullD c (α_ X Y Z).hom (crossD (by omega) x (crossD hb y z)) := by
  have e := (((dRcup K).cross_isAssoc fun U => (dRcup_dga U.unop).assoc).cell X Y Z).H
    ha hb hc x y z
  exact e.trans (Cx.Pairing.post_H_apply _ _ _ _ _)

private lemma isUnitD :
    (dRcup K).cross.IsUnit ((dRconst _).f 0 (Cx.single.mk 0 1)) :=
  (dRcup K).cross_isUnit_of_dga (fun U => (dRconst U.unop).f 0 (Cx.single.mk 0 1))
    (fun U => dRcup_dga U.unop)
    (fun f => congrArg (fun a => Cx.Hom.f a 0 _) (dRconst_naturality (SemiCartesianMonoidalCategory.toUnit f)))

private lemma unitD_eq :
    unitD K 1 = (𝟙_ (Cell (SchFT K))).CD.cl
      ((cohSingleIso _ _).inv.f 0 ((dRconst _).f 0 (Cx.single.mk 0 1))) := by
  rw [unitD,constD_apply,Cx.single.HEquiv_symm_apply,Cx.Hom.H_cl _ (Cx.single.cycle _)]
  exact Cx.Hom.H_cl _ isUnitD.cycle

lemma crossD_one_left (x : X.HD i) :
    crossD (zero_add i) (unitD K 1) x = pullD i (λ_ X).hom x := by
  rw [unitD_eq]
  exact isUnitD.cell.leftH X x

lemma crossD_one_right (x : X.HD i) :
    crossD (add_zero i) x (unitD K 1) = pullD i (ρ_ X).hom x := by
  rw [unitD_eq]
  exact isUnitD.cell.rightH X x

lemma singleD_crossD {A B : SchFT K} (h : i+j=k)
    (x : (single A).HD i) (y : (single B).HD j) :
    singleD k (A ⊗ B)
      (pullD k (tensorSingleIso (MonoidalCategory.tensor _) A B).inv (crossD h x y)) =
      ((dRcup K).cross.app A B).H h (singleD i A x) (singleD j B y) := by
  have e := ((dRcup K).cross.cell_single A B).H h x y
  rw [Cx.Hom.comp_H] at e
  exact e

variable {s t i' j' k' : ℤ} (h : i+j=k)

lemma shiftD_crossD (a : s+i'=i) (b : t+j'=j) (d : (s+t)+k'=k)
    (x : (X.shift s).HD i) (y : (Y.shift t).HD j) :
    (X ⊗ Y).shiftD d
      (pullD k (tensorShift (MonoidalCategory.tensor (SchFT K)) X Y s t).inv
        (crossD h x y)) =
      Cx.sign (t*i') • crossD (k := k') (by omega) (X.shiftD a x) (Y.shiftD b y) :=
  ((dRcup K).cross).H_cell_shift h a b d x y

lemma shiftD_crossD_left (a : s+i'=i) (d : s+k'=k)
    (x : (X.shift s).HD i) (y : Y.HD j) :
    (X ⊗ Y).shiftD d
      (pullD k (tensorShiftLeft (MonoidalCategory.tensor (SchFT K)) X Y s).inv
        (crossD h x y)) =
      crossD (by omega) (X.shiftD a x) y :=
  ((dRcup K).cross).H_cell_shiftLeft h a d x y

lemma shiftD_crossD_right (b : t+j'=j) (d : t+k'=k)
    (x : X.HD i) (y : (Y.shift t).HD j) :
    (X ⊗ Y).shiftD d
      (pullD k (tensorShiftRight (MonoidalCategory.tensor (SchFT K)) X Y t).inv
        (crossD h x y)) =
      Cx.sign (t*i) • crossD (k := k') (by omega) x (Y.shiftD b y) :=
  ((dRcup K).cross).H_cell_shiftRight h b d x y

end Cell
end OAI.NumberTheory.Transcendence
