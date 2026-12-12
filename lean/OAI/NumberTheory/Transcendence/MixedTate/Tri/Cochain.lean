module

public import OAI.NumberTheory.Transcendence.Geo.Cx.ConeF
public import Mathlib.Algebra.Homology.Functor
public import Mathlib.Algebra.Homology.HomotopyCategory.Shift

/-!
# Comparing Cx with Mathlib's CochainComplex

* `Cx.toCochain`, `Cx.ofCochain`, `Cx.cochainEquiv`.
* `Cx.toCochainF D`, `Cx.ofCochainF D`, `Cx.cochainEquivF D`: comparing
  diagrams of complexes with complexes in a functor category.
* Mathlib integer shift on `D ⥤ Cx`. Compatibility with `toCochainF`.

This is used for triangulated categories of cells and presheaves.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Cx

open CategoryTheory

universe u

/-- Re-bundle an additive homomorphism (keeping explicit bundled endpoints). -/
def abHom {X Y : AddCommGrpCat.{u}} (f : X →+ Y) : X ⟶ Y := AddCommGrpCat.ofHom f

@[simp] lemma abHom_hom {X Y : AddCommGrpCat.{u}} (f : X →+ Y) :
    (abHom f).hom = f := rfl

@[simp] lemma abHom_apply {X Y : AddCommGrpCat.{u}} (f : X →+ Y) (x : X) :
    abHom f x = f x := rfl

/-! ## Plain complexes -/

variable {i j : ℤ}

def abD (A : Cx.{u}) (i j : ℤ) : A.E i ⟶ A.E j :=
  if h : i+1=j then abHom (A.d h) else 0

lemma abD_eq (A : Cx.{u}) (h : i+1=j) :
    A.abD i j = abHom (A.d h) := dite_eq_left h

set_option backward.isDefEq.respectTransparency false in
@[implicit_reducible] def toCochain : Cx.{u} ⥤ CochainComplex AddCommGrpCat ℤ where
  obj A :=
    { X := A.E
      d := A.abD
      shape i j h := dite_eq_right (show i+1≠j from h)
      d_comp_d' _ _ _ h k := by rw [abD_eq A h, abD_eq A k]; ext; simp }
  map f :=
    { f i := abHom (f.f i)
      comm' _ _ h := by dsimp; rw [abD_eq _ h, abD_eq _ h]; ext; simp [Hom.comm] }
  map_id _ := rfl
  map_comp _ _ := rfl

@[simp] lemma toCochain_obj_X (A : Cx.{u}) (i) : (toCochain.obj A).X i = A.E i := rfl

lemma toCochain_obj_d (A : Cx.{u}) (i j) :
    (toCochain.obj A).d i j = A.abD i j := rfl

lemma toCochain_obj_d_eq (A : Cx.{u}) (h : i+1=j) :
    (toCochain.obj A).d i j = abHom (A.d h) := A.abD_eq h

@[simp] lemma toCochain_map_f {A B : Cx.{u}} (f : A ⟶ B) (i) :
    (toCochain.map f).f i = abHom (f.f i) := rfl

instance : toCochain.{u}.Additive where
  map_add := rfl

@[implicit_reducible] def ofCochain : CochainComplex AddCommGrpCat ℤ ⥤ Cx.{u} where
  obj K :=
    { E := K.X
      d {i j} _ := (K.d i j).hom
      d_d {i j k} _ _ x := ConcreteCategory.congr_hom (K.d_comp_d i j k) x }
  map f :=
    { f i := (f.f i).hom
      comm {i j} _ x := ConcreteCategory.congr_hom (f.comm i j) x }
  map_id _ := rfl
  map_comp _ _ := rfl

section
variable {K L : CochainComplex AddCommGrpCat.{u} ℤ}

@[simp] lemma ofCochain_obj_E : (ofCochain.obj K).E = K.X := rfl

@[simp] lemma ofCochain_obj_d (h : i+1=j) :
    (ofCochain.obj K).d h = (K.d i j).hom := rfl

@[simp] lemma ofCochain_map_f (f : K ⟶ L) (i) :
    (ofCochain.map f).f i = (f.f i).hom := rfl

instance : ofCochain.{u}.Additive where
  map_add := rfl

end


private lemma comp_obj {C D E : Type*} [Category* C] [Category* D] [Category* E]
    (F : C ⥤ D) (G : D ⥤ E) (X : C) : (F ⋙ G).obj X = G.obj (F.obj X) := rfl
attribute [local simp] comp_obj

@[implicit_reducible] def cochainEquiv : Cx.{u} ≌ CochainComplex AddCommGrpCat ℤ where
  functor := toCochain
  inverse := ofCochain
  unitIso := NatIso.ofComponents (fun A =>
    { hom :=
        { f i := AddMonoidHom.id (A.E i)
          comm h _ := by simp [toCochain_obj_d_eq _ h] }
      inv :=
        { f i := AddMonoidHom.id (A.E i)
          comm h _ := by simp [toCochain_obj_d_eq _ h] }
      hom_inv_id := rfl
      inv_hom_id := rfl }) (fun _ => rfl)
  counitIso := NatIso.ofComponents (fun K =>
    HomologicalComplex.Hom.isoOfComponents (fun i => Iso.refl (K.X i))
      (fun _ _ h => by dsimp; rw [toCochain_obj_d_eq _ h]; rfl)) (fun _ => rfl)
  functor_unitIso_comp _ := rfl

instance : toCochain.{u}.IsEquivalence :=
  cochainEquiv.isEquivalence_functor
instance : ofCochain.{u}.IsEquivalence :=
  cochainEquiv.isEquivalence_inverse

/-! ## Commuting diagrams and complexes -/

namespace Commute

open Limits

variable {D V : Type*} [Category* D] [Category* V] [HasZeroMorphisms V]
  {ι : Type*} {c : ComplexShape ι}

def functor : (D ⥤ HomologicalComplex V c) ⥤ HomologicalComplex (D ⥤ V) c where
  obj F :=
    { X i := F ⋙ HomologicalComplex.eval V c i
      d i j :=
        { app x := (F.obj x).d i j
          naturality _ _ f := (F.map f).comm i j }
      shape i j h := NatTrans.ext (funext (fun x => (F.obj x).shape i j h))
      d_comp_d' i j k _ _ := NatTrans.ext (funext (fun x => (F.obj x).d_comp_d i j k)) }
  map τ :=
    { f i := Functor.whiskerRight τ (HomologicalComplex.eval V c i)
      comm' i j _ := NatTrans.ext (funext (fun x => (τ.app x).comm i j)) }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Completes the future work noted in Mathlib Algebra.Homology.Functor. -/
def equivalence :
    (D ⥤ HomologicalComplex V c) ≌ HomologicalComplex (D ⥤ V) c where
  functor := functor
  inverse := HomologicalComplex.complexOfFunctorsToFunctorToComplex
  unitIso := .refl _
  counitIso := .refl _
  functor_unitIso_comp _ := Category.id_comp _

end Commute

/-! ## Diagrams -/

variable (D : Type*) [Category* D]

abbrev Diagrams := CochainComplex (D ⥤ AddCommGrpCat.{u}) ℤ

def cochainEquivF : (D ⥤ Cx.{u}) ≌ Diagrams D :=
  cochainEquiv.congrRight.trans Commute.equivalence

/- We eta-expand objects here to control transparency of degrees. -/

variable {D}

@[implicit_reducible] def degreeF (P : D ⥤ Cx.{u}) (i : ℤ) : D ⥤ AddCommGrpCat.{u} where
  obj x := (P.obj x).E i
  map f := abHom ((P.map f).f i)
  map_id _ := by rw [P.map_id]; rfl
  map_comp _ _ := by rw [P.map_comp]; rfl

@[simp] lemma degreeF_obj (P : D ⥤ Cx.{u}) (i x) :
    (degreeF P i).obj x = (P.obj x).E i := rfl
@[simp] lemma degreeF_map (P : D ⥤ Cx.{u}) (i) {x y} (f : x ⟶ y) :
    (degreeF P i).map f = abHom ((P.map f).f i) := rfl

variable (D)

@[implicit_reducible] def toCochainF : (D ⥤ Cx.{u}) ⥤ Diagrams D :=
  { (cochainEquivF D).functor with
    obj P := { (cochainEquivF D).functor.obj P with X := degreeF P } }

@[implicit_reducible] def ofCochainF : Diagrams D ⥤ (D ⥤ Cx.{u}) :=
  { (cochainEquivF D).inverse with
    obj K :=
      { (cochainEquivF D).inverse.obj K with
        obj x :=
          { ((cochainEquivF D).inverse.obj K).obj x with E := fun i => (K.X i).obj x } } }

instance : (toCochainF.{u} D).IsEquivalence := (cochainEquivF D).isEquivalence_functor
instance : (ofCochainF.{u} D).IsEquivalence := (cochainEquivF D).isEquivalence_inverse
instance : (toCochainF.{u} D).Additive where map_add := rfl
instance : (ofCochainF.{u} D).Additive where map_add := rfl

variable {D} {P Q : D ⥤ Cx.{u}} {x y : D}

@[simp] lemma toCochainF_X (P : D ⥤ Cx.{u}) :
    ((toCochainF D).obj P).X = degreeF P := rfl

lemma toCochainF_d_app (P : D ⥤ Cx.{u}) (i j x) :
    (((toCochainF D).obj P).d i j).app x = (P.obj x).abD i j := rfl

lemma toCochainF_d_app_eq (P : D ⥤ Cx.{u}) (h : i+1=j) (x) :
    (((toCochainF D).obj P).d i j).app x = abHom ((P.obj x).d h) :=
  (P.obj x).abD_eq h

@[simp] lemma toCochainF_f_app (f : P ⟶ Q) (i x) :
    (((toCochainF D).map f).f i).app x = abHom ((f.app x).f i) := rfl

section
variable {K L : Diagrams.{u} D}

@[simp] lemma ofCochainF_E (i) :
    (((ofCochainF D).obj K).obj x).E i = (K.X i).obj x := rfl

@[simp] lemma ofCochainF_d (h : i+1=j) :
    (((ofCochainF D).obj K).obj x).d h = ((K.d i j).app x).hom := rfl

@[simp] lemma ofCochainF_map (f : x ⟶ y) (i) :
    (((ofCochainF D).obj K).map f).f i = ((K.X i).map f).hom := rfl

@[simp] lemma ofCochainF_app_f (f : K ⟶ L) (x i) :
    (((ofCochainF D).map f).app x).f i = ((f.f i).app x).hom := rfl

end

/-! ## Shifts on diagrams -/

@[implicit_reducible]
def shiftingF (D : Type*) [Category* D] (n : ℤ) :
    (D ⥤ Cx.{u}) ⥤ (D ⥤ Cx.{u}) where
  obj P := shiftF P n
  map f := shiftF.map f n
  map_id _ := rfl
  map_comp _ _ := rfl

@[simp] lemma shiftingF_obj (n) :
    (shiftingF D n).obj P = shiftF P n := rfl
@[simp] lemma shiftingF_map (n) (f : P ⟶ Q) :
    (shiftingF D n).map f = shiftF.map f n := rfl

variable (P)

def shiftFZero : shiftF P 0 ≅ P :=
  NatIso.ofComponents (fun x => (P.obj x).shiftZero) (by intros; dsimp; ext; simp)

def shiftFAdd {m n k : ℤ} (h : m+n=k) : shiftF P k ≅ shiftF (shiftF P m) n :=
  NatIso.ofComponents (fun x => ((P.obj x).shiftAdd h).symm) (by intros; dsimp; ext; simp)

@[simp] lemma shiftFZero_hom_app : (shiftFZero P).hom.app x = (P.obj x).shiftZero.hom := rfl
@[simp] lemma shiftFZero_inv_app : (shiftFZero P).inv.app x = (P.obj x).shiftZero.inv := rfl

@[simp] lemma shiftFAdd_hom_app {m n k} (h : m+n=k) :
    (shiftFAdd P h).hom.app x = ((P.obj x).shiftAdd h).inv := rfl
@[simp] lemma shiftFAdd_inv_app {m n k} (h : m+n=k) :
    (shiftFAdd P h).inv.app x = ((P.obj x).shiftAdd h).hom := rfl

variable {P}

def shiftingFZero : shiftingF.{u} D 0 ≅ 𝟭 _ :=
  NatIso.ofComponents (fun P => shiftFZero P) (by intros; dsimp; ext; simp)

def shiftingFAdd (m n : ℤ) : shiftingF.{u} D (m+n) ≅ shiftingF D m ⋙ shiftingF D n :=
  NatIso.ofComponents (fun P => shiftFAdd P rfl) (by intros; dsimp; ext; dsimp; ext; simp)

lemma shiftingFZero_hom : (shiftingFZero).hom.app P = (shiftFZero P).hom := rfl
lemma shiftingFZero_inv : (shiftingFZero).inv.app P = (shiftFZero P).inv := rfl

lemma shiftingFAdd_hom (m n) : (shiftingFAdd m n).hom.app P = (shiftFAdd P rfl).hom := rfl
lemma shiftingFAdd_inv (m n) : (shiftingFAdd m n).inv.app P = (shiftFAdd P rfl).inv := rfl

lemma val_shift_eqToHom (A : Cx.{u}) {m n : ℤ} (h : m = n)
    (z : (A.shift m).E i) :
    shift.val ((eqToHom (congrArg A.shift h)).f i z) =
      A.reindex (by omega) (shift.val z) := by subst n; simp

attribute [local simp] shiftingFZero_hom shiftingFZero_inv shiftingFAdd_hom shiftingFAdd_inv

@[implicit_reducible] def shiftCoreF : ShiftMkCore (D ⥤ Cx.{u}) ℤ where
  F := shiftingF D
  zero := shiftingFZero
  add := shiftingFAdd
  assoc_hom_app a b c R := by ext; dsimp; ext; simp [val_shift_eqToHom _ (add_assoc a b c)]
  zero_add_hom_app a R := by ext; dsimp; ext; simp [val_shift_eqToHom _ (zero_add a)]
  add_zero_hom_app a R := by ext; dsimp; ext; simp [val_shift_eqToHom _ (add_zero a)]

instance : HasShift (D ⥤ Cx.{u}) ℤ := hasShiftMk _ _ shiftCoreF

instance (n : ℤ) : (shiftFunctor (D ⥤ Cx.{u}) n).Additive where
  map_add := rfl

lemma shiftFunctor_obj (n : ℤ) : P⟦n⟧ = shiftF P n := rfl
lemma shiftFunctor_map (f : P ⟶ Q) (n : ℤ) : f⟦n⟧' = shiftF.map f n := rfl

lemma shiftFunctorZero_hom :
    (shiftFunctorZero _ ℤ).hom.app P = (shiftFZero P).hom := by
  rw [ShiftMkCore.shiftFunctorZero_eq shiftCoreF]
  rfl

lemma shiftFunctorZero_inv :
    (shiftFunctorZero _ ℤ).inv.app P = (shiftFZero P).inv := by
  rw [ShiftMkCore.shiftFunctorZero_eq shiftCoreF]
  rfl

lemma shiftFunctorAdd_hom (m n : ℤ) :
    (shiftFunctorAdd _ m n).hom.app P = (shiftFAdd P rfl).hom := by
  rw [ShiftMkCore.shiftFunctorAdd_eq shiftCoreF]
  rfl

lemma shiftFunctorAdd_inv (m n : ℤ) :
    (shiftFunctorAdd _ m n).inv.app P = (shiftFAdd P rfl).inv := by
  rw [ShiftMkCore.shiftFunctorAdd_eq shiftCoreF]
  rfl

/-! ## Shift compatibility -/

variable (P)


set_option backward.isDefEq.respectTransparency false in
def toCochainFShift (n : ℤ) :
    (toCochainF D).obj (shiftF P n) ≅
      (CochainComplex.shiftFunctor _ n).obj ((toCochainF D).obj P) :=
  HomologicalComplex.Hom.isoOfComponents (fun i => Iso.refl (degreeF P (i+n))) (by
    intro i j h
    change i+1=j at h
    have h' : i+n+1=j+n := by omega
    ext x
    simp [toCochainF_d_app_eq _ h, toCochainF_d_app_eq _ h']
    rfl)

set_option backward.isDefEq.respectTransparency false in
lemma toCochainFShift_hom_f (n i : ℤ) :
    (toCochainFShift P n).hom.f i = 𝟙 (degreeF P (i+n)) := rfl

set_option backward.isDefEq.respectTransparency false in
lemma toCochainFShift_inv_f (n i : ℤ) :
    (toCochainFShift P n).inv.f i = 𝟙 (degreeF P (i+n)) := rfl

lemma toCochainF_XIsoOfEq_apply (h : i = j) (z : (P.obj x).E i) :
    ((((toCochainF D).obj P).XIsoOfEq h).hom.app x) z =
      (P.obj x).reindex h z := by subst j; simp

set_option backward.isDefEq.respectTransparency false in
def toCochainFComm (D : Type*) [Category* D] (n : ℤ) :
    shiftFunctor _ n ⋙ toCochainF.{u} D ≅ toCochainF D ⋙ shiftFunctor _ n :=
  NatIso.ofComponents (fun P => toCochainFShift P n) (fun _ => rfl)

set_option backward.isDefEq.respectTransparency false in
instance : (toCochainF.{u} D).CommShift ℤ where
  commShiftIso := toCochainFComm D
  commShiftIso_zero := by
    ext R i a z
    let K := (toCochainF D).obj R
    change z = ((K.XIsoOfEq (show i = i+0 by omega)).hom.app a)
      ((R.obj a).reindex (add_zero i) z)
    rw [toCochainF_XIsoOfEq_apply, reindex_reindex, reindex_refl]
  commShiftIso_add m n := by
    ext R i a z
    rw [Functor.CommShift.isoAdd_hom_app]
    have h : i+n+m = i+(m+n) := by omega
    let K := (toCochainF D).obj R
    change z = ((K.XIsoOfEq h).hom.app a)
      ((R.obj a).reindex h.symm z)
    rw [toCochainF_XIsoOfEq_apply, reindex_reindex, reindex_refl]

set_option backward.isDefEq.respectTransparency false in
lemma toCochainF_commShiftIso_hom_app (n : ℤ) :
    ((toCochainF D).commShiftIso n).hom.app P = (toCochainFShift P n).hom := rfl

set_option backward.isDefEq.respectTransparency false in
lemma toCochainF_commShiftIso_inv_app (n : ℤ) :
    ((toCochainF D).commShiftIso n).inv.app P = (toCochainFShift P n).inv := rfl

end OAI.NumberTheory.Transcendence.Cx
