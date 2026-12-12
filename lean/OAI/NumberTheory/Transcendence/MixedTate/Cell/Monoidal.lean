module

public import OAI.NumberTheory.Transcendence.MixedTate.Cell.Tensor
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.Preadditive

/-!
# Tensor coherence for cells

Naturality and coherence of external tensors, and lift (symmetric) monoidal structure
to cells.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Prod
open FreeAbelianGroup (of)

namespace OAI.NumberTheory.Transcendence.Cell
open ZArrow

universe v₁ u₁ v₂ u₂ v₃ u₃ v₁₂ u₁₂ v₂₃ u₂₃ v u

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {E : Type u₃} [Category.{v₃} E]
  {CD : Type u₁₂} [Category.{v₁₂} CD] {DE : Type u₂₃} [Category.{v₂₃} DE]
  {R : Type u} [Category.{v} R]

section
variable (F : C × D ⥤ CD) (G : D × E ⥤ DE) (L : CD × E ⥤ R) (N : C × DE ⥤ R)

/-- An associativity isomorphism of external tensors. -/
structure Assoc where
  iso (X : C) (Y : D) (Z : E) :
    L.obj (F.obj (X,Y), Z) ≅ N.obj (X, G.obj (Y,Z))
  naturality {X X' : C} {Y Y' : D} {Z Z' : E}
    (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    L.map (F.map (f ×ₘ g) ×ₘ h) ≫ (iso X' Y' Z').hom =
      (iso X Y Z).hom ≫ N.map (f ×ₘ G.map (g ×ₘ h))

variable (A : Cell C) (B : Cell D)

lemma parity_tensor (i i' : A.ι) (j j' : B.ι) :
    (tensor F A B).parity (i,j) (i',j') = tensorZ F (A.parity i i') (B.parity j j') := by
  simp [parity, tensorZ_delta, ← mul_smul, Cx.sign_add, mul_comm]

lemma delta_tensor (i i' : A.ι) (j j' : B.ι) :
    delta (tensor F A B).X (i,j) (i',j') = tensorZ F (delta A.X i i') (delta B.X j j') :=
  (tensorZ_delta ..).symm

end

namespace Assoc
variable {F : C × D ⥤ CD} {G : D × E ⥤ DE} {L : CD × E ⥤ R} {N : C × DE ⥤ R}
  (e : Assoc F G L N)

lemma tensorZ_assoc {X X' : C} {Y Y' : D} {Z Z' : E}
    (f : X ⟶ℤ X') (g : Y ⟶ℤ Y') (h : Z ⟶ℤ Z') :
    comp (tensorZ L (tensorZ F f g) h) (of (e.iso X' Y' Z').hom) =
      comp (of (e.iso X Y Z).hom) (tensorZ N f (tensorZ G g h)) := by
  induction f using FreeAbelianGroup.induction_on <;> try solve | simp [-tensorZ_of_of, *]
  induction g using FreeAbelianGroup.induction_on <;> try solve | simp [-tensorZ_of_of, *]
  induction h using FreeAbelianGroup.induction_on <;> simp_all [naturality]

variable (A : Cell C) (B : Cell D) (P : Cell E)

def lift : tensor L (tensor F A B) P ≅ tensor N A (tensor G B P) :=
  diagIso (Equiv.prodAssoc ..)
    (fun i => of (e.iso (A.X i.1.1) (B.X i.1.2) (P.X i.2)).hom)
    (fun i => of (e.iso (A.X i.1.1) (B.X i.1.2) (P.X i.2)).inv)
    (by simp [add_assoc]) (by
      rintro ⟨⟨i,j⟩,k⟩ ⟨⟨i',j'⟩,k'⟩
      simp only [tensor_d]
      rw (transparency := .default) [delta_tensor G B P j j' k k',
        parity_tensor F A B i i' j j']
      simp only [tensorZ_add_left, tensorZ_add_right, add_comp, comp_add, add_assoc]
      symm
      refine congrArg₂ (· + ·) ?_ ?_
      · exact e.tensorZ_assoc ..
      refine congrArg₂ (· + ·) ?_ ?_ <;> exact e.tensorZ_assoc ..)
    (fun ⟨⟨i,j⟩,k⟩ => (ZArrow.of_comp_of _ _).trans (congrArg of (e.iso (A.X i) (B.X j) (P.X k)).hom_inv_id))
    (fun ⟨⟨i,j⟩,k⟩ => (ZArrow.of_comp_of _ _).trans (congrArg of (e.iso (A.X i) (B.X j) (P.X k)).inv_hom_id))

lemma hom_spot (i j k) :
    (e.lift A B P).hom.Spot ((i,j),k) (i,(j,k))
      (of (e.iso (A.X i) (B.X j) (P.X k)).hom) := by
  unfold lift
  exact diagIso_hom_spot ..

lemma inv_spot (i j k) :
    (e.lift A B P).inv.Spot (i,(j,k)) ((i,j),k)
      (of (e.iso (A.X i) (B.X j) (P.X k)).inv) :=
  Hom.Spot.inverse (e.hom_spot ..) _ (by simp) (by simp)

variable {A B P} {A' : Cell C} {B' : Cell D} {P' : Cell E}

@[reassoc] lemma lift_naturality (f : A ⟶ A') (g : B ⟶ B') (h : P ⟶ P') :
    tensorMap L (tensorMap F f g) h ≫ (e.lift A' B' P').hom =
      (e.lift A B P).hom ≫ tensorMap N f (tensorMap G g h) := by
  ext ⟨⟨i,j⟩,k⟩ ⟨i',j',k'⟩
  rw [(e.hom_spot A' B' P' i' j' k').pre, (e.hom_spot A B P i j k).post]
  exact e.tensorZ_assoc ..

end Assoc

section
variable (F : C × D ⥤ E) (G : D × C ⥤ E)

/-- An external braiding isomorphism. -/
structure Braid where
  iso (X : C) (Y : D) : F.obj (X,Y) ≅ G.obj (Y,X)
  naturality {X X' : C} {Y Y' : D} (f : X ⟶ X') (g : Y ⟶ Y') :
    F.map (f ×ₘ g) ≫ (iso X' Y').hom =
      (iso X Y).hom ≫ G.map (g ×ₘ f)

namespace Braid
variable {F G} (e : Braid F G)

lemma tensorZ_swap {X X' : C} {Y Y' : D}
    (f : X ⟶ℤ X') (g : Y ⟶ℤ Y') :
    comp (tensorZ F f g) (of (e.iso X' Y').hom) =
      comp (of (e.iso X Y).hom) (tensorZ G g f) := by
  induction f using FreeAbelianGroup.induction_on <;> try solve | simp [*]
  induction g using FreeAbelianGroup.induction_on <;> simp_all [naturality]

variable (A : Cell C) (B : Cell D)

open Cx (sign)

lemma comm (i i' : A.ι) (j j' : B.ι) :
    comp (sign (A.deg i * B.deg j) • of (e.iso (A.X i) (B.X j)).hom)
        ((tensor G B A).d (j,i) (j',i')) =
      comp ((tensor F A B).d (i,j) (i',j'))
        (sign (A.deg i' * B.deg j') • of (e.iso (A.X i') (B.X j')).hom) := by
  simp [tensor_d, tensorZ_swap, smul_add]
  rw [add_comm]
  congr 1
  · obtain rfl|h := eq_or_ne j j'
    · by_cases h : A.deg i = A.deg i' + 1
      · simp [h, add_mul, Cx.sign_add, mul_smul]
      · simp [A.d_deg _ _ h]
    · simp [h]
  · obtain rfl|h := eq_or_ne i i'
    · by_cases h : B.deg j = B.deg j' + 1
      · simp [h, mul_add, Cx.sign_add, mul_smul]
      · simp [B.d_deg _ _ h]
    · simp [h]

def lift : tensor F A B ≅ tensor G B A :=
  diagIso (Equiv.prodComm ..)
    (fun i => sign (A.deg i.1 * B.deg i.2) • of (e.iso (A.X i.1) (B.X i.2)).hom)
    (fun i => sign (A.deg i.1 * B.deg i.2) • of (e.iso (A.X i.1) (B.X i.2)).inv)
    (by simp [add_comm]) (fun _ _ => e.comm ..)
    (by simp) (by simp)

lemma hom_spot (i j) :
    (e.lift A B).hom.Spot (i,j) (j,i)
      (sign (A.deg i * B.deg j) • of (e.iso (A.X i) (B.X j)).hom) := by
  unfold lift
  exact diagIso_hom_spot ..

lemma inv_spot (i j) :
    (e.lift A B).inv.Spot (j,i) (i,j)
      (sign (A.deg i * B.deg j) • of (e.iso (A.X i) (B.X j)).inv) :=
  Hom.Spot.inverse (e.hom_spot ..) _ (by simp) (by simp)

variable {A B} {A' : Cell C} {B' : Cell D}

@[reassoc] lemma lift_naturality (f : A ⟶ A') (g : B ⟶ B') :
    tensorMap F f g ≫ (e.lift A' B').hom =
      (e.lift A B).hom ≫ tensorMap G g f := by
  ext ⟨i,j⟩ ⟨j',i'⟩
  rw [(e.hom_spot A' B' i' j').pre, (e.hom_spot A B i j).post]
  simp [tensorZ_swap]
  obtain h|h := eq_or_ne (A.deg i) (A'.deg i')
  · obtain h'|h' := eq_or_ne (B.deg j) (B'.deg j')
    · rw [h, h']
    · simp [g.f_deg _ _ h']
  · simp [f.f_deg _ _ h]

end Braid
end

/-! ## Monoidal structure -/

variable [MonoidalCategory C]

open MonoidalCategory
local notation "T" => MonoidalCategory.tensor C

def monoidalAssoc : Assoc T T T T where
  iso := associator
  naturality f g h := associator_naturality f g h

attribute [local simp] functor_comp_obj functor_id_obj sectL_obj sectR_obj

@[local simp] lemma monoidalAssoc_iso (X Y Z : C) :
    monoidalAssoc.iso X Y Z = α_ X Y Z := rfl
@[local simp] lemma monoidal_tensor_obj (p : C × C) :
    (T).obj p = p.1 ⊗ p.2 := rfl

def unitL : sectR (𝟙_ C) C ⋙ T ≅ 𝟭 C :=
  NatIso.ofComponents (fun X => λ_ X) (by intros; simp)
def unitR : sectL C (𝟙_ C) ⋙ T ≅ 𝟭 C :=
  NatIso.ofComponents (fun X => ρ_ X) (by intros; simp)

instance : MonoidalCategoryStruct (Cell C) where
  tensorObj := Cell.tensor T
  tensorHom := tensorMap T
  whiskerLeft A := tensorMap T (𝟙 A)
  whiskerRight f B := tensorMap T f (𝟙 B)
  tensorUnit := single (𝟙_ C)
  associator := monoidalAssoc.lift
  leftUnitor A := tensorSingleLeft T _ A ≪≫ mapNatIso A unitL ≪≫ mapIdIso A
  rightUnitor A := tensorSingleRight T A _ ≪≫ mapNatIso A unitR ≪≫ mapIdIso A

variable (A B P : Cell C)

lemma tensorObj_def : A ⊗ B = Cell.tensor T A B := rfl
lemma tensorUnit_def : 𝟙_ (Cell C) = single (𝟙_ C) := rfl

@[simp] lemma tensorObj_ι : (A ⊗ B).ι = (A.ι × B.ι) := rfl
@[simp] lemma tensorObj_X : (A ⊗ B).X = fun i => A.X i.1 ⊗ B.X i.2 := rfl
@[simp] lemma tensorObj_deg (i) : (A ⊗ B).deg i = A.deg i.1 + B.deg i.2 := rfl
@[simp] lemma tensorUnit_ι : (𝟙_ (Cell C)).ι = Unit := rfl
@[simp] lemma tensorUnit_X : (𝟙_ (Cell C)).X = fun _ => 𝟙_ C := rfl
@[simp] lemma tensorUnit_deg (i) : (𝟙_ (Cell C)).deg i = 0 := rfl

lemma associator_hom_spot (i j k) :
    (α_ A B P).hom.Spot ((i,j),k) (i,(j,k))
      (of (α_ (A.X i) (B.X j) (P.X k)).hom) :=
  monoidalAssoc.hom_spot A B P i j k
lemma associator_inv_spot (i j k) :
    (α_ A B P).inv.Spot (i,(j,k)) ((i,j),k)
      (of (α_ (A.X i) (B.X j) (P.X k)).inv) :=
  monoidalAssoc.inv_spot A B P i j k

lemma leftUnitor_def : λ_ A = tensorSingleLeft T _ A ≪≫ mapNatIso A unitL ≪≫ mapIdIso A := rfl
lemma rightUnitor_def : ρ_ A = tensorSingleRight T A _ ≪≫ mapNatIso A unitR ≪≫ mapIdIso A := rfl

lemma leftUnitor_hom_spot (i) :
    (λ_ A).hom.Spot ((),i) i (of (λ_ (A.X i)).hom) :=
  ((tensorSingleLeft_hom_spot T _ A i).comp
    ((mapTrans_spot A unitL.hom i).comp (mapIdIso_hom_spot A i))).congr (by erw [ZArrow.id_comp, ZArrow.comp_id]; rfl)
lemma leftUnitor_inv_spot (i) :
    (λ_ A).inv.Spot i ((),i) (of (λ_ (A.X i)).inv) :=
  Hom.Spot.inverse (leftUnitor_hom_spot ..) _ (by simp) (by simp)
lemma rightUnitor_hom_spot (i) :
    (ρ_ A).hom.Spot (i,()) i (of (ρ_ (A.X i)).hom) :=
  ((tensorSingleRight_hom_spot T A _ i).comp
    ((mapTrans_spot A unitR.hom i).comp (mapIdIso_hom_spot A i))).congr (by erw [ZArrow.id_comp, ZArrow.comp_id]; rfl)
lemma rightUnitor_inv_spot (i) :
    (ρ_ A).inv.Spot i (i,()) (of (ρ_ (A.X i)).inv) :=
  Hom.Spot.inverse (rightUnitor_hom_spot ..) _ (by simp) (by simp)

variable {A B P} {A' B' : Cell C}

lemma tensorHom_eq (f : A ⟶ A') (g : B ⟶ B') : f ⊗ₘ g = tensorMap T f g := rfl
lemma whiskerLeft_eq (A : Cell C) (g : B ⟶ B') : A ◁ g = tensorMap T (𝟙 A) g := rfl
lemma whiskerRight_eq (f : A ⟶ A') (B : Cell C) : f ▷ B = tensorMap T f (𝟙 B) := rfl

lemma Hom.Spot.tensorHom {f : A ⟶ A'} {g : B ⟶ B'} {i j k l a b}
    (h : f.Spot i j a) (h' : g.Spot k l b) :
    (f ⊗ₘ g).Spot (i,k) (j,l) (tensorZ T a b) :=
  h.tensorMap T h'

lemma Hom.Spot.whiskerRight {f : A ⟶ A'} {i j a} (h : f.Spot i j a)
    (B : Cell C) (k : B.ι) :
    (f ▷ B).Spot (i,k) (j,k) (tensorZ T a (of (𝟙 (B.X k)))) :=
  h.tensorHom (.id _)
lemma Hom.Spot.whiskerLeft {g : B ⟶ B'} {j k b} (h : g.Spot j k b)
    (A : Cell C) (i : A.ι) :
    (A ◁ g).Spot (i,j) (i,k) (tensorZ T (of (𝟙 (A.X i))) b) :=
  (Hom.Spot.id i).tensorHom h

instance : MonoidalCategory (Cell C) where
  tensorHom_def := by
    intros; simp [tensorHom_eq, whiskerLeft_eq, whiskerRight_eq, tensorObj_def, tensorMap_comp_tensorMap]
  id_tensorHom_id := tensorMap_id T
  tensorHom_comp_tensorHom := tensorMap_comp_tensorMap T
  whiskerLeft_id := tensorMap_id T
  id_whiskerRight := tensorMap_id T
  associator_naturality := monoidalAssoc.lift_naturality
  leftUnitor_naturality := by
    intros; simp [leftUnitor_def, whiskerLeft_eq, tensorUnit_def, tensorObj_def,
      tensorSingleLeft_naturality_assoc, mapTrans_naturality_assoc, mapIdIso_naturality]
  rightUnitor_naturality := by
    intros; simp [rightUnitor_def, whiskerRight_eq, tensorUnit_def, tensorObj_def,
      tensorSingleRight_naturality_assoc, mapTrans_naturality_assoc, mapIdIso_naturality]
  pentagon W X Y Z := by
    apply Hom.ext
    rintro ⟨⟨⟨i,j⟩,k⟩,l⟩
    refine (((associator_hom_spot W X Y i j k).whiskerRight Z l).comp
      ((associator_hom_spot W (X ⊗ Y) Z i (j,k) l).comp
        ((associator_hom_spot X Y Z j k l).whiskerLeft W i))).compare
      ((associator_hom_spot (W ⊗ X) Y Z (i,j) k l).comp
        (associator_hom_spot W X (Y ⊗ Z) i j (k,l))) ?_
    simp
  triangle X Y := by
    apply Hom.ext
    rintro ⟨⟨i,⟨⟩⟩,j⟩
    refine ((associator_hom_spot X (𝟙_ (Cell C)) Y i () j).comp
      ((leftUnitor_hom_spot Y j).whiskerLeft X i)).compare
      ((rightUnitor_hom_spot X i).whiskerRight Y j) ?_
    simp

instance : MonoidalPreadditive (Cell C) where
  whiskerLeft_zero := tensorMap_zero_right ..
  zero_whiskerRight := tensorMap_zero_left ..
  whiskerLeft_add _ _ := tensorMap_add_right ..
  add_whiskerRight _ _ := tensorMap_add_left ..

open BraidedCategory

section
variable [BraidedCategory C]

def monoidalBraid : Braid T T where
  iso := braiding
  naturality f g := braiding_naturality f g

def braid (A B : Cell C) : A ⊗ B ≅ B ⊗ A := monoidalBraid.lift A B

lemma braid_hom_spot (A B : Cell C) (i j) :
    (braid A B).hom.Spot (i,j) (j,i)
      (Cx.sign (A.deg i * B.deg j) • of (β_ (A.X i) (B.X j)).hom) :=
  monoidalBraid.hom_spot A B i j

instance : BraidedCategory (Cell C) where
  braiding := braid
  braiding_naturality_right _ _ _ _ := monoidalBraid.lift_naturality _ _
  braiding_naturality_left _ _ := monoidalBraid.lift_naturality _ _
  hexagon_forward X Y Z := by
    apply Hom.ext
    rintro ⟨⟨i,j⟩,k⟩
    refine ((associator_hom_spot X Y Z i j k).comp
      ((braid_hom_spot X (Y ⊗ Z) i (j,k)).comp
        (associator_hom_spot Y Z X j k i))).compare
      (((braid_hom_spot X Y i j).whiskerRight Z k).comp
        ((associator_hom_spot Y X Z j i k).comp
          ((braid_hom_spot X Z i k).whiskerLeft Y j))) ?_
    simp [mul_add, Cx.sign_add, ← mul_smul]
    rw [mul_comm]
  hexagon_reverse X Y Z := by
    apply Hom.ext
    rintro ⟨i,j,k⟩
    refine ((associator_inv_spot X Y Z i j k).comp
      ((braid_hom_spot (X ⊗ Y) Z (i,j) k).comp
        (associator_inv_spot Z X Y k i j))).compare
      (((braid_hom_spot Y Z j k).whiskerLeft X i).comp
        ((associator_inv_spot X Z Y i k j).comp
          ((braid_hom_spot X Z i k).whiskerRight Y j))) ?_
    simp [add_mul, Cx.sign_add, ← mul_smul]

lemma braiding_hom_spot (A B : Cell C) (i j) :
    (β_ A B).hom.Spot (i,j) (j,i)
      (Cx.sign (A.deg i * B.deg j) • of (β_ (A.X i) (B.X j)).hom) :=
  braid_hom_spot A B i j

lemma braiding_inv_spot (A B : Cell C) (i j) :
    (β_ A B).inv.Spot (j,i) (i,j)
      (Cx.sign (A.deg i * B.deg j) • of (β_ (A.X i) (B.X j)).inv) :=
  monoidalBraid.inv_spot A B i j

end

instance [SymmetricCategory C] : SymmetricCategory (Cell C) where
  symmetry X Y := by
    apply Hom.ext
    rintro ⟨i,j⟩
    exact ((braiding_hom_spot X Y i j).comp (braiding_hom_spot Y X j i)).compare
      (.id _) (by simp [mul_comm])

/-! ### Functors single and map -/

open CategoryTheory.Functor LaxMonoidal OplaxMonoidal Monoidal

omit [MonoidalCategory C] in
lemma singleMap_spot {X Y : C} (f : X ⟶ Y) :
    (singleMap f).Spot () () (of f) :=
  ⟨⟨rfl, fun _ h => (h rfl).elim⟩, fun _ h => (h rfl).elim⟩

lemma singleMu_spot (X Y : C) :
    ((tensorSingleIso T X Y).hom : single X ⊗ single Y ⟶ single (X ⊗ Y)).Spot ((),()) ()
      (of (𝟙 (X ⊗ Y))) :=
  tensorSingleIso_hom_spot ..

instance : (singleFunctor C).Monoidal :=
  CoreMonoidal.toMonoidal
  { εIso := Iso.refl _
    μIso := tensorSingleIso T
    μIso_hom_natural_left f Z := by
      simpa [whiskerRight_eq, tensorObj_def] using tensorSingleIso_naturality T f (𝟙 Z)
    μIso_hom_natural_right X f := by
      simpa [whiskerLeft_eq, tensorObj_def] using tensorSingleIso_naturality T (𝟙 X) f
    associativity X Y Z := Hom.ext fun ⟨⟨⟨⟩,⟨⟩⟩,⟨⟩⟩ =>
      (((singleMu_spot X Y).whiskerRight (single Z) ()).comp
        ((singleMu_spot (X ⊗ Y) Z).comp (singleMap_spot (α_ X Y Z).hom))).compare
      ((associator_hom_spot (single X) (single Y) (single Z) () () ()).comp
        (((singleMu_spot Y Z).whiskerLeft (single X) ()).comp (singleMu_spot X (Y ⊗ Z))))
        (by simp)
    left_unitality X := by
      rw [Iso.refl_hom, id_whiskerRight, Category.id_comp]
      exact Hom.ext fun ⟨⟨⟩,⟨⟩⟩ =>
        (leftUnitor_hom_spot (single X) ()).compare
          ((singleMu_spot (𝟙_ C) X).comp (singleMap_spot (λ_ X).hom)) (by simp)
    right_unitality X := by
      rw [Iso.refl_hom, MonoidalCategory.whiskerLeft_id, Category.id_comp]
      exact Hom.ext fun ⟨⟨⟩,⟨⟩⟩ =>
        (rightUnitor_hom_spot (single X) ()).compare
          ((singleMu_spot X (𝟙_ C)).comp (singleMap_spot (ρ_ X).hom)) (by simp) }

lemma singleFunctor_ε : ε (singleFunctor C) = 𝟙 _ := rfl
lemma singleFunctor_η : η (singleFunctor C) = 𝟙 _ := rfl
lemma singleFunctor_μ (X Y : C) :
    μ (singleFunctor C) X Y = (tensorSingleIso T X Y).hom := rfl
lemma singleFunctor_δ (X Y : C) :
    δ (singleFunctor C) X Y = (tensorSingleIso T X Y).inv := rfl

instance [BraidedCategory C] : (singleFunctor C).Braided where
  braided X Y := Hom.ext fun ⟨⟨⟩,⟨⟩⟩ =>
    ((singleMu_spot X Y).comp (singleMap_spot (β_ X Y).hom)).compare
      ((braiding_hom_spot (single X) (single Y) () ()).comp (singleMu_spot Y X))
      (by simp)

variable [MonoidalCategory D] (F : C ⥤ D)

section
variable [F.Monoidal]

def mapUnit : 𝟙_ (Cell D) ≅ (𝟙_ (Cell C)).map F :=
  singleIso (εIso F) ≪≫ (mapSingleIso F _).symm

def mapMu (A B : Cell C) : A.map F ⊗ B.map F ≅ (A ⊗ B).map F :=
  tensorComparisonIso A B (μNatIso F)

lemma mapUnit_spot :
    (mapUnit F).hom.Spot () () (of (ε F)) :=
  ⟨⟨by simp [mapUnit, tensorUnit_def, comp_f], fun _ h => (h rfl).elim⟩,
    fun _ h => (h rfl).elim⟩

lemma mapMu_spot (A B : Cell C) (i j) :
    (mapMu F A B).hom.Spot (i,j) (i,j) (of (μ F (A.X i) (B.X j))) :=
  tensorComparison_spot A B (μNatIso F).hom _

lemma mapMu_natural (f : A ⟶ A') (g : B ⟶ B') :
    (mapMap F f ⊗ₘ mapMap F g) ≫ (mapMu F A' B').hom =
      (mapMu F A B).hom ≫ mapMap F (f ⊗ₘ g) :=
  tensorComparison_naturality (μNatIso F).hom f g

instance : (mapFunctor F).Monoidal :=
  CoreMonoidal.toMonoidal
  { εIso := mapUnit F
    μIso := mapMu F
    μIso_hom_natural_left f Z := by simpa using mapMu_natural F f (𝟙 Z)
    μIso_hom_natural_right X g := by simpa using mapMu_natural F (𝟙 X) g
    associativity X Y Z := Hom.ext fun ⟨⟨i,j⟩,k⟩ =>
      (((mapMu_spot F X Y i j).whiskerRight (Z.map F) k).comp
        ((mapMu_spot F (X ⊗ Y) Z (i,j) k).comp ((associator_hom_spot X Y Z i j k).map F))).compare
      ((associator_hom_spot (X.map F) (Y.map F) (Z.map F) i j k).comp
        (((mapMu_spot F Y Z j k).whiskerLeft (X.map F) i).comp (mapMu_spot F X (Y ⊗ Z) i (j,k))))
        (by simp)
    left_unitality X := Hom.ext fun ⟨⟨⟩,i⟩ =>
      (leftUnitor_hom_spot (X.map F) i).compare
      (((mapUnit_spot F).whiskerRight (X.map F) i).comp
        ((mapMu_spot F (𝟙_ (Cell C)) X () i).comp ((leftUnitor_hom_spot X i).map F)))
      (by simp)
    right_unitality X := Hom.ext fun ⟨i,⟨⟩⟩ =>
      (rightUnitor_hom_spot (X.map F) i).compare
      (((mapUnit_spot F).whiskerLeft (X.map F) i).comp
        ((mapMu_spot F X (𝟙_ (Cell C)) i ()).comp ((rightUnitor_hom_spot X i).map F)))
      (by simp) }

end

instance [BraidedCategory C] [BraidedCategory D] [F.Braided] : (mapFunctor F).Braided where
  braided X Y := Hom.ext fun ⟨i,j⟩ =>
    ((mapMu_spot F X Y i j).comp ((braiding_hom_spot X Y i j).map F)).compare
    ((braiding_hom_spot (X.map F) (Y.map F) i j).comp (mapMu_spot F Y X j i))
    (by simp)

variable [F.Monoidal]

lemma mapFunctor_ε : ε (mapFunctor F) = (mapUnit F).hom := rfl
lemma mapFunctor_η : η (mapFunctor F) = (mapUnit F).inv := rfl
lemma mapFunctor_μ (A B : Cell C) : μ (mapFunctor F) A B = (mapMu F A B).hom := rfl
lemma mapFunctor_δ (A B : Cell C) : δ (mapFunctor F) A B = (mapMu F A B).inv := rfl

lemma mapMu_inv_spot (A B : Cell C) (i j) :
    (mapMu F A B).inv.Spot (i,j) (i,j) (of (δ F (A.X i) (B.X j))) :=
  Hom.Spot.inverse (mapMu_spot F A B i j) _ (by simp) (by simp)

lemma mapUnit_inv_spot :
    (mapUnit F).inv.Spot () () (of (η F)) :=
  Hom.Spot.inverse (mapUnit_spot F) _ (by simp) (by simp)

end OAI.NumberTheory.Transcendence.Cell
