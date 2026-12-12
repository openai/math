module

public import OAI.NumberTheory.Transcendence.MixedTate.Cell.Tensor
public import OAI.NumberTheory.Transcendence.MixedTate.Cell.CohOps

/-!
# Iterated cochains on tensor cells

* `overRight F P X`: the coefficients on D obtained for fixed X in C.
* `vary F P B`: cochains on B varying in X.
* `flatten F P A B`: identification of iterated cochains with tensor
  cochains. There is no sign.
-/

@[expose] public section
noncomputable section

open CategoryTheory Opposite
open FreeAbelianGroup (of)
namespace OAI.NumberTheory.Transcendence.Cell
open ZArrow Cx

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
variable (F : C × D ⥤ E) (P : Eᵒᵖ ⥤ Cx)
variable {X X' X'' : C} {Y Y' : D} {A A' : Cell C} {B B' : Cell D} {n : ℤ}

/-- Definitionally (sectR X D ⋙ F).op ⋙ P. -/
@[implicit_reducible] def overRight (X : C) : Dᵒᵖ ⥤ Cx :=
  { (Prod.sectR X D ⋙ F).op ⋙ P with
    obj := fun Y ↦ P.obj (op (F.obj (X, unop Y)))
    map := fun f ↦ P.map (F.map (Prod.mkHom (𝟙 X) f.unop)).op }

@[simp] lemma overRight_obj (X : C) (Y : Dᵒᵖ) :
    (overRight F P X).obj Y = P.obj (op (F.obj (X, unop Y))) := rfl

@[simp] lemma overRight_map (X : C) {Y Y' : Dᵒᵖ} (f : Y ⟶ Y') :
    (overRight F P X).map f = P.map (F.map (Prod.mkHom (𝟙 X) f.unop)).op := rfl

lemma act_overRight (X : C) (b : Y ⟶ℤ Y') :
    act (overRight F P X) b = act P (tensorZ F (of (𝟙 X)) b) := by
  induction b using FreeAbelianGroup.induction_on <;> simp_all

def overRightMap (f : X ⟶ X') : overRight F P X' ⟶ overRight F P X where
  app Y := P.map (F.map (Prod.mkHom f (𝟙 (unop Y)))).op
  naturality Y Z g := by
    simp only [overRight_map, ← P.map_comp, ← op_comp, ← F.map_comp]
    simp

@[simp] lemma overRightMap_app (f : X ⟶ X') (Y) :
    (overRightMap F P f).app Y = P.map (F.map (Prod.mkHom f (𝟙 (unop Y)))).op := rfl

@[simp] lemma overRightMap_id (X : C) : overRightMap F P (𝟙 X) = 𝟙 _ := by
  ext Y : 2
  change P.map (F.map (𝟙 (X,unop Y))).op = 𝟙 _
  rw [F.map_id, op_id, P.map_id]

@[simp] lemma overRightMap_comp (f : X ⟶ X') (g : X' ⟶ X'') :
    overRightMap F P (f ≫ g) = overRightMap F P g ≫ overRightMap F P f := by
  ext Y : 2
  simp only [NatTrans.comp_app, overRightMap_app, ← P.map_comp, ← op_comp, ← F.map_comp]
  simp

/-- Cochains on B as coefficients on C. -/
@[implicit_reducible] def vary (B : Cell D) : Cᵒᵖ ⥤ Cx where
  obj X := B.coh (overRight F P X.unop)
  map f := B.cohTrans (overRightMap F P f.unop)
  map_id _ := by simp
  map_comp _ _ := by simp

@[simp] lemma vary_obj (B : Cell D) (X : Cᵒᵖ) :
    (vary F P B).obj X = B.coh (overRight F P X.unop) := rfl

@[simp] lemma vary_map {X X' : Cᵒᵖ} (B : Cell D) (f : X ⟶ X') :
    (vary F P B).map f = B.cohTrans (overRightMap F P f.unop) := rfl

lemma val_act_vary (a : X ⟶ℤ X') (x : (B.coh (overRight F P X')).E n) (j q) :
    ((act (vary F P B) a).f n x).val j q =
      (act P (tensorZ F a (of (𝟙 (B.X j))))).f q (x.val j q) := by
  induction a using FreeAbelianGroup.induction_on <;> simp_all

/-- Effect of maps in the right cell. -/
def varyPull (g : B ⟶ B') : vary F P B' ⟶ vary F P B where
  app X := pull (overRight F P X.unop) g
  naturality _ _ f := (cohTrans_naturality (overRightMap F P f.unop) g).symm

@[simp] lemma varyPull_app (g : B ⟶ B') (X) :
    (varyPull F P g).app X = pull (overRight F P X.unop) g := rfl

@[simp] lemma varyPull_id (B : Cell D) : varyPull F P (𝟙 B) = 𝟙 _ := by
  ext X : 2; simp

@[simp] lemma varyPull_comp {B'' : Cell D} (g : B ⟶ B') (g' : B' ⟶ B'') :
    varyPull F P (g ≫ g') = varyPull F P g' ≫ varyPull F P g := by
  ext X : 2; simp

/-! ## Flattening -/

def flattenEquiv (A : Cell C) (B : Cell D) (n : ℤ) :
    (A.coh (vary F P B)).E n ≃+ ((tensor F A B).coh P).E n where
  toFun x :=
    ⟨fun ij q ↦ (x.val ij.1 (B.deg ij.2 + q)).val ij.2 q,
     fun ij q h ↦ by rw [x.supp _ _ (by simpa [add_assoc] using h)]; rfl⟩
  invFun y :=
    ⟨fun i r ↦
      ⟨fun j q ↦ if B.deg j + q = r then y.val (i,j) q else 0,
       fun _ _ h ↦ ite_eq_right h⟩, by
         intro i r h
         apply coh_ext'
         rintro j q rfl
         simpa using y.supp (i,j) q (by simpa [add_assoc] using h)⟩
  map_add' _ _ := rfl
  left_inv _ := by
    apply coh_ext'
    intro i r _
    apply coh_ext'
    rintro j q rfl
    simp
  right_inv _ := by ext; simp; rfl

@[simp] lemma val_flattenEquiv (x : (A.coh (vary F P B)).E n) (ij) (q) :
    (flattenEquiv F P A B n x).val ij q = (x.val ij.1 (B.deg ij.2 + q)).val ij.2 q := rfl

section sum
variable {ι κ : Type} [Fintype ι] [Fintype κ] {U : ι → C} {V : κ → D}
variable {q : ℤ} (z : ∀ i j, (P.obj (op (F.obj (U i, V j)))).E q)

private lemma sum_right (j : κ) (a : ∀ i, X ⟶ℤ U i) :
    ∑ i, ∑ k, (act P (tensorZ F (a i) (delta V j k))).f q (z i k) =
      ∑ i, (act P (tensorZ F (a i) (of (𝟙 (V j))))).f q (z i j) := by
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_eq_single j (fun k h ↦ by simp [Ne.symm h]), delta_self]

private lemma sum_left (i : ι) (b : ∀ j, Y ⟶ℤ V j) :
    ∑ k, ∑ j, (act P (tensorZ F (delta U i k) (b j))).f q (z k j) =
      ∑ j, (act P (tensorZ F (of (𝟙 (U i))) (b j))).f q (z i j) := by
  rw [Fintype.sum_eq_single i (fun k h ↦ by simp [Ne.symm h]), delta_self]

end sum

lemma val_tensor_d {m : ℤ} (x : ((tensor F A B).coh P).E m)
    (h : m + 1 = n) (i : A.ι) (j : B.ι) (q) :
    (((tensor F A B).coh P).d h x).val (i,j) q =
    (∑ i', (act P (tensorZ F (A.d i i') (of (𝟙 (B.X j))))).f q (x.val (i',j) q)) +
      sign (A.deg i) • ((∑ j', (act P (tensorZ F (of (𝟙 (A.X i))) (B.d j j'))).f q
        (x.val (i,j') q)) + sign (B.deg j) •
        (P.obj (op (F.obj (A.X i, B.X j)))).d (sub_add_cancel q 1)
          (x.val (i,j) (q-1))) := by
  simp [val_d, Fintype.sum_prod_type, tensor_d, parity, Finset.sum_add_distrib,
    ← Finset.smul_sum, sum_right, sum_left, sign_add, smul_add, ← mul_smul, add_assoc]

def flatten (A : Cell C) (B : Cell D) :
    A.coh (vary F P B) ≅ (tensor F A B).coh P :=
  isoOfEquiv (flattenEquiv F P A B) (by
    intro m n h x
    ext ⟨i,j⟩ q
    rw [val_tensor_d]
    simp [val_d]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl (fun _ _ ↦ (val_act_vary ..).symm)) ?_
    refine congrArg₂ (· + ·) (congrArg (_ • ·) (Finset.sum_congr rfl ?_)) ?_
    · intro j' _
      rw [act_overRight]
      by_cases e : B.deg j = B.deg j' + 1
      · rw [show B.deg j + q - 1 = B.deg j' + q by omega]
      · simp [B.d_deg _ _ e]
    · rw [add_sub_assoc])

@[simp] lemma val_flatten (x : (A.coh (vary F P B)).E n) (ij) (q) :
    ((flatten F P A B).hom.f n x).val ij q =
      (x.val ij.1 (B.deg ij.2 + q)).val ij.2 q := rfl

@[simp] lemma val_flatten_inv (y : ((tensor F A B).coh P).E n) (i j q) :
    (((flatten F P A B).inv.f n y).val i (B.deg j + q)).val j q =
      y.val (i,j) q := by
  rw [← val_flatten F P _ (i,j), iso_inv_hom_apply]

@[reassoc] lemma flatten_left (f : A ⟶ A') (B : Cell D) :
    pull (vary F P B) f ≫ (flatten F P A B).hom =
      (flatten F P A' B).hom ≫ pull P (tensorMap F f (𝟙 B)) := by
  ext n x ⟨i,j⟩ q
  simp [val_pull, Fintype.sum_prod_type, sum_right]
  exact Finset.sum_congr rfl fun _ _ ↦ val_act_vary ..

@[reassoc] lemma flatten_right (A : Cell C) (g : B ⟶ B') :
    A.cohTrans (varyPull F P g) ≫ (flatten F P A B).hom =
      (flatten F P A B').hom ≫ pull P (tensorMap F (𝟙 A) g) := by
  ext n x ⟨i,j⟩ q
  simp [val_pull, Fintype.sum_prod_type, sum_left]
  apply Finset.sum_congr rfl
  intro j' _
  rw [act_overRight]
  by_cases e : B.deg j = B'.deg j'
  · rw [e]
  · simp [g.f_deg _ _ e]

@[reassoc] lemma flatten_naturality (f : A ⟶ A') (g : B ⟶ B') :
    pull (vary F P B') f ≫ A.cohTrans (varyPull F P g) ≫ (flatten F P A B).hom =
      (flatten F P A' B').hom ≫ pull P (tensorMap F f g) := by
  rw [flatten_right, flatten_left_assoc, ← pull_comp, tensorMap_comp_tensorMap,
    Category.id_comp, Category.comp_id]

section scalar
variable (R : Type*) [Ring R] [ScalarF R P]

instance (X : C) : ScalarF R (overRight F P X) :=
  ScalarF.comp' R (Prod.sectR X D ⋙ F).op P

lemma overRightMap_linear (f : X ⟶ X') :
    (NatX.ofNatTrans (overRightMap F P f)).Linear R :=
  fun Y ↦ ScalarF.linear (R := R) (P := P) (F.map (Prod.mkHom f (𝟙 Y.unop))).op

instance (B : Cell D) : ScalarF R (vary F P B) where
  scalar X := inferInstanceAs (Scalar (B.coh (overRight F P X.unop)) R)
  linear f := cohNat_linear (A := B) (overRightMap_linear F P R f.unop)

lemma flatten_linear :
    (flatten F P A B).hom.Linear R := fun _ _ _ ↦ rfl

lemma varyPull_linear (g : B ⟶ B') :
    (NatX.ofNatTrans (varyPull F P g)).Linear R :=
  fun X ↦ pull_linear (overRight F P X.unop) R g

end scalar

section coefficients
variable {P} {Q : Eᵒᵖ ⥤ Cx} (α : NatX P Q)

def overRightNat (X : C) : NatX (overRight F P X) (overRight F Q X) where
  app Y := α.app (op (F.obj (X,Y.unop)))
  naturality _ := α.naturality _

@[simp] lemma overRightNat_app (X : C) (Y) :
    (overRightNat F α X).app Y = α.app (op (F.obj (X,Y.unop))) := rfl

def varyNat (B : Cell D) : NatX (vary F P B) (vary F Q B) where
  app X := B.cohNat (overRightNat F α X.unop)
  naturality := by
    intros
    ext
    simp
    ext
    simp
    exact square_f_apply (α.naturality _) _

@[simp] lemma varyNat_app (B : Cell D) (X) :
    (varyNat F α B).app X = B.cohNat (overRightNat F α X.unop) := rfl

lemma flatten_nat :
    (flatten F Q A B).hom.comp (A.cohNat (varyNat F α B)) =
      ((tensor F A B).cohNat α).comp (flatten F P A B).hom := rfl

end coefficients

end OAI.NumberTheory.Transcendence.Cell
