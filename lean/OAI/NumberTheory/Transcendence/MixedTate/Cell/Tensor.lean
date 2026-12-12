module

public import OAI.NumberTheory.Transcendence.MixedTate.Cell.Map
public import Mathlib.CategoryTheory.Products.Basic

/-!
# External tensor of cells

Given a functor `F : C × D ⥤ E`, `Cell.tensor F A B` has index
set the product index set, with the usual tensor differential.

Also compatibility with mapping the input cells by functors
(`tensorMapMapIso`), functoriality in F and the inputs.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Prod
open FreeAbelianGroup (of)

namespace OAI.NumberTheory.Transcendence
universe v₁ u₁ v₂ u₂ v₃ u₃

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {E : Type u₃} [Category.{v₃} E] (F : C × D ⥤ E)

/-! ### Integral tensor of formal arrows -/

namespace ZArrow
variable {X X' X'' : C} {Y Y' Y'' : D}

def tensorAdd :
    (X ⟶ℤ X') →+ (Y ⟶ℤ Y') →+ (F.obj (X,Y) ⟶ℤ F.obj (X',Y')) :=
  FreeAbelianGroup.lift fun f =>
    FreeAbelianGroup.map fun g => F.map (f ×ₘ g)

def tensorZ (f : X ⟶ℤ X') (g : Y ⟶ℤ Y') : F.obj (X,Y) ⟶ℤ F.obj (X',Y') :=
  tensorAdd F f g

@[simp] lemma tensorAdd_apply (f : X ⟶ℤ X') (g : Y ⟶ℤ Y') :
    tensorAdd F f g = tensorZ F f g := rfl

@[simp] lemma tensorZ_zero_left (g : Y ⟶ℤ Y') :
    tensorZ F (0 : X ⟶ℤ X') g =
      0 :=
  map_zero ((tensorAdd F).flip g)

@[simp] lemma tensorZ_add_left (x y : X ⟶ℤ X') (g : Y ⟶ℤ Y') :
    tensorZ F (x + y) g =
      tensorZ F x g + tensorZ F y g :=
  map_add ((tensorAdd F).flip g) x y

@[simp] lemma tensorZ_sub_left (x y : X ⟶ℤ X') (g : Y ⟶ℤ Y') :
    tensorZ F (x - y) g =
      tensorZ F x g - tensorZ F y g :=
  map_sub ((tensorAdd F).flip g) x y

@[simp] lemma tensorZ_neg_left (x : X ⟶ℤ X') (g : Y ⟶ℤ Y') :
    tensorZ F (-x) g =
      -tensorZ F x g :=
  map_neg ((tensorAdd F).flip g) x

@[simp] lemma tensorZ_nsmul_left (n : ℕ) (x : X ⟶ℤ X') (g : Y ⟶ℤ Y') :
    tensorZ F (n • x) g =
      n • tensorZ F x g :=
  map_nsmul ((tensorAdd F).flip g) n x

@[simp] lemma tensorZ_zsmul_left (n : ℤ) (x : X ⟶ℤ X') (g : Y ⟶ℤ Y') :
    tensorZ F (n • x) g =
      n • tensorZ F x g :=
  map_zsmul ((tensorAdd F).flip g) n x

lemma tensorZ_sum_left {ι : Type*} (s : Finset ι) (φ : ι → (X ⟶ℤ X')) (g : Y ⟶ℤ Y') :
    tensorZ F (∑ a ∈ s, φ a) g =
      ∑ a ∈ s, tensorZ F (φ a) g :=
  map_sum ((tensorAdd F).flip g) φ s

@[simp] lemma tensorZ_zero_right (f : X ⟶ℤ X') :
    tensorZ F f (0 : Y ⟶ℤ Y') =
      0 :=
  map_zero (tensorAdd F f)

@[simp] lemma tensorZ_add_right (f : X ⟶ℤ X') (x y : Y ⟶ℤ Y') :
    tensorZ F f (x + y) =
      tensorZ F f x + tensorZ F f y :=
  map_add (tensorAdd F f) x y

@[simp] lemma tensorZ_sub_right (f : X ⟶ℤ X') (x y : Y ⟶ℤ Y') :
    tensorZ F f (x - y) =
      tensorZ F f x - tensorZ F f y :=
  map_sub (tensorAdd F f) x y

@[simp] lemma tensorZ_neg_right (f : X ⟶ℤ X') (x : Y ⟶ℤ Y') :
    tensorZ F f (-x) =
      -tensorZ F f x :=
  map_neg (tensorAdd F f) x

@[simp] lemma tensorZ_nsmul_right (f : X ⟶ℤ X') (n : ℕ) (x : Y ⟶ℤ Y') :
    tensorZ F f (n • x) =
      n • tensorZ F f x :=
  map_nsmul (tensorAdd F f) n x

@[simp] lemma tensorZ_zsmul_right (f : X ⟶ℤ X') (n : ℤ) (x : Y ⟶ℤ Y') :
    tensorZ F f (n • x) =
      n • tensorZ F f x :=
  map_zsmul (tensorAdd F f) n x

lemma tensorZ_sum_right (f : X ⟶ℤ X') {ι : Type*} (s : Finset ι) (φ : ι → (Y ⟶ℤ Y')) :
    tensorZ F f (∑ a ∈ s, φ a) =
      ∑ a ∈ s, tensorZ F f (φ a) :=
  map_sum (tensorAdd F f) φ s

@[simp] lemma tensorZ_of_of (f : X ⟶ X') (g : Y ⟶ Y') :
    tensorZ F (of f) (of g) = of (F.map (f ×ₘ g)) := by
  simp [tensorZ, tensorAdd, FreeAbelianGroup.map_of_apply]

lemma prod_map_id (X : C) (Y : D) :
    F.map (𝟙 X ×ₘ 𝟙 Y) = 𝟙 _ :=
  F.map_id _

lemma tensorZ_comp (f : X ⟶ℤ X') (g : Y ⟶ℤ Y')
    (f' : X' ⟶ℤ X'') (g' : Y' ⟶ℤ Y'') :
    tensorZ F (comp f f') (comp g g') =
      comp (tensorZ F f g) (tensorZ F f' g') := by
  induction f using FreeAbelianGroup.induction_on <;> try solve | simp [*]
  induction g using FreeAbelianGroup.induction_on <;> try solve | simp [*]
  induction f' using FreeAbelianGroup.induction_on <;> try solve | simp [-tensorZ_of_of, -of_comp_of, *]
  induction g' using FreeAbelianGroup.induction_on <;> simp_all [← F.map_comp]

lemma tensorZ_id (X : C) (Y : D) :
    tensorZ F (of (𝟙 X)) (of (𝟙 Y)) = of (𝟙 _) := by simp [prod_map_id]

lemma tensorZ_mcomp {ι κ : Type*} [Fintype ι] [Fintype κ] {U : ι → C} {V : κ → D}
    (f : ∀ i, X ⟶ℤ U i) (g : ∀ j, Y ⟶ℤ V j)
    (f' : ∀ i, U i ⟶ℤ X') (g' : ∀ j, V j ⟶ℤ Y') :
    (∑ i, ∑ j, comp (tensorZ F (f i) (g j)) (tensorZ F (f' i) (g' j))) =
      tensorZ F (∑ i, comp (f i) (f' i)) (∑ j, comp (g j) (g' j)) := by
  rw [tensorZ_sum_left]
  simp only [tensorZ_sum_right, tensorZ_comp]

lemma tensorZ_delta {ι κ : Type*} (X : ι → C) (Y : κ → D)
    (i i' : ι) (j j' : κ) :
    tensorZ F (delta X i i') (delta Y j j') =
      delta (fun p => F.obj (X p.1, Y p.2)) (i,j) (i',j') := by
  obtain rfl|h := eq_or_ne i i'
  · obtain rfl|g := eq_or_ne j j' <;> simp [*, prod_map_id]
  · simp [h]

end ZArrow

namespace Cell
open ZArrow
attribute [local simp] ZArrow.prod_map_id

variable {A A' A'' : Cell C} {B B' B'' : Cell D}

/-- The parity matrix, `(-1)^deg` on the diagonal. -/
def parity (A : Cell C) (i j : A.ι) : A.X i ⟶ℤ A.X j :=
  Cx.sign (A.deg i) • delta A.X i j

@[simp] lemma parity_self (i : A.ι) :
    A.parity i i = Cx.sign (A.deg i) • of (𝟙 (A.X i)) := by simp [parity]

@[simp] lemma parity_of_ne {i j : A.ι} (h : i ≠ j) : A.parity i j = 0 :=
  by simp [parity, h]

@[simp] lemma parity_comp {Y : C} (f : ∀ j, A.X j ⟶ℤ Y) (i : A.ι) :
    ∑ j, comp (A.parity i j) (f j) = Cx.sign (A.deg i) • f i := by
  rw [Fintype.sum_eq_single i (fun j h => by simp [h.symm])]
  simp

@[simp] lemma comp_parity {X : C} (f : ∀ j, X ⟶ℤ A.X j) (i : A.ι) :
    ∑ j, comp (f j) (A.parity j i) = Cx.sign (A.deg i) • f i := by
  rw [Fintype.sum_eq_single i (fun j h => by simp [h])]
  simp

lemma parity_d (i k : A.ι) :
    ∑ j, comp (A.parity i j) (A.d j k) = -∑ j, comp (A.d i j) (A.parity j k) := by
  rw [parity_comp, comp_parity]
  by_cases h : A.deg i = A.deg k + 1
  · simp [h]
  · simp [A.d_deg _ _ h]

lemma parity_f (f : A ⟶ A') (i : A.ι) (k : A'.ι) :
    ∑ j, comp (A.parity i j) (f.f j k) = ∑ j, comp (f.f i j) (A'.parity j k) := by
  rw [parity_comp, comp_parity]
  by_cases h : A.deg i = A'.deg k
  · rw [h]
  · simp [f.f_deg _ _ h]

@[implicit_reducible]
def tensor (A : Cell C) (B : Cell D) : Cell E where
  ι := A.ι × B.ι
  deg i := A.deg i.1 + B.deg i.2
  X i := F.obj (A.X i.1, B.X i.2)
  d i j := tensorZ F (A.d i.1 j.1) (delta B.X i.2 j.2) +
    tensorZ F (A.parity i.1 j.1) (B.d i.2 j.2)
  d_deg := by
    rintro ⟨a,b⟩ ⟨a',b'⟩ h
    dsimp at h ⊢
    refine (congrArg₂ (· + ·) ?_ ?_).trans (add_zero 0)
    · obtain rfl|e := eq_or_ne b b'
      · simp [A.d_deg a a' (by omega)]
      · simp [e]
    · obtain rfl|e := eq_or_ne a a'
      · simp [B.d_deg b b' (by omega)]
      · simp [e]
  dd := by
    intro i k
    simp only [Fintype.sum_prod_type, add_comp, comp_add, Finset.sum_add_distrib]
    rw [tensorZ_mcomp, tensorZ_mcomp, tensorZ_mcomp, tensorZ_mcomp, parity_d]
    simp

@[simp] lemma tensor_ι : (tensor F A B).ι = (A.ι × B.ι) := rfl
@[simp] lemma tensor_deg (i) :
    (tensor F A B).deg i = A.deg i.1 + B.deg i.2 := rfl
@[simp] lemma tensor_X :
    (tensor F A B).X = fun i => F.obj (A.X i.1, B.X i.2) := rfl

lemma tensor_d (i j) :
    (tensor F A B).d i j =
      tensorZ F (A.d i.1 j.1) (delta B.X i.2 j.2) +
      tensorZ F (A.parity i.1 j.1) (B.d i.2 j.2) := rfl

def tensorMap (f : A ⟶ A') (g : B ⟶ B') :
    tensor F A B ⟶ tensor F A' B' where
  f i j := tensorZ F (f.f i.1 j.1) (g.f i.2 j.2)
  f_deg i j h := by
    simp only [tensor_deg] at h
    by_cases h₁ : A.deg i.1 = A'.deg j.1
    · simp [g.f_deg _ _ (show B.deg i.2 ≠ B'.deg j.2 by omega)]
    · simp [f.f_deg _ _ h₁]
  comm i k := by
    simp only [tensor_d, tensor_ι, tensor_X, add_comp, comp_add,
      Fintype.sum_prod_type, Finset.sum_add_distrib]
    rw [tensorZ_mcomp, tensorZ_mcomp, tensorZ_mcomp, tensorZ_mcomp,
      f.comm, g.comm, parity_f]
    simp

@[simp] lemma tensorMap_f (f : A ⟶ A') (g : B ⟶ B') (i j) :
    (tensorMap F f g).f i j = tensorZ F (f.f i.1 j.1) (g.f i.2 j.2) := rfl

@[simp] lemma tensorMap_id (A : Cell C) (B : Cell D) :
    tensorMap F (𝟙 A) (𝟙 B) = 𝟙 _ := by
  ext ⟨_,_⟩ ⟨_,_⟩; simp [tensorZ_delta]

lemma tensorMap_comp (f : A ⟶ A') (g : B ⟶ B')
    (f' : A' ⟶ A'') (g' : B' ⟶ B'') :
    tensorMap F (f ≫ f') (g ≫ g') =
      tensorMap F f g ≫ tensorMap F f' g' := by
  ext
  simp only [comp_f, tensorMap_f, tensor_ι, tensor_X, Fintype.sum_prod_type]
  rw [tensorZ_mcomp]

@[reassoc] lemma tensorMap_comp_tensorMap (f : A ⟶ A') (g : B ⟶ B')
    (f' : A' ⟶ A'') (g' : B' ⟶ B'') :
    tensorMap F f g ≫ tensorMap F f' g' = tensorMap F (f ≫ f') (g ≫ g') :=
  (tensorMap_comp ..).symm

def tensorMapAdd : (A ⟶ A') →+ (B ⟶ B') →+ (tensor F A B ⟶ tensor F A' B') :=
  Cx.biAdd (tensorMap F) (by intros; ext; simp) (by intros; ext; simp)

@[simp] lemma tensorMapAdd_apply (f : A ⟶ A') (g : B ⟶ B') :
    tensorMapAdd F f g = tensorMap F f g := rfl

@[simp] lemma tensorMap_zero_left (g : B ⟶ B') :
    tensorMap F (0 : A ⟶ A') g =
      0 :=
  map_zero ((tensorMapAdd F).flip g)

@[simp] lemma tensorMap_add_left (x y : A ⟶ A') (g : B ⟶ B') :
    tensorMap F (x + y) g =
      tensorMap F x g + tensorMap F y g :=
  map_add ((tensorMapAdd F).flip g) x y

@[simp] lemma tensorMap_sub_left (x y : A ⟶ A') (g : B ⟶ B') :
    tensorMap F (x - y) g =
      tensorMap F x g - tensorMap F y g :=
  map_sub ((tensorMapAdd F).flip g) x y

@[simp] lemma tensorMap_neg_left (x : A ⟶ A') (g : B ⟶ B') :
    tensorMap F (-x) g =
      -tensorMap F x g :=
  map_neg ((tensorMapAdd F).flip g) x

@[simp] lemma tensorMap_nsmul_left (n : ℕ) (x : A ⟶ A') (g : B ⟶ B') :
    tensorMap F (n • x) g =
      n • tensorMap F x g :=
  map_nsmul ((tensorMapAdd F).flip g) n x

@[simp] lemma tensorMap_zsmul_left (n : ℤ) (x : A ⟶ A') (g : B ⟶ B') :
    tensorMap F (n • x) g =
      n • tensorMap F x g :=
  map_zsmul ((tensorMapAdd F).flip g) n x

lemma tensorMap_sum_left {ι : Type*} (s : Finset ι) (φ : ι → (A ⟶ A')) (g : B ⟶ B') :
    tensorMap F (∑ a ∈ s, φ a) g =
      ∑ a ∈ s, tensorMap F (φ a) g :=
  map_sum ((tensorMapAdd F).flip g) φ s

@[simp] lemma tensorMap_zero_right (f : A ⟶ A') :
    tensorMap F f (0 : B ⟶ B') =
      0 :=
  map_zero (tensorMapAdd F f)

@[simp] lemma tensorMap_add_right (f : A ⟶ A') (x y : B ⟶ B') :
    tensorMap F f (x + y) =
      tensorMap F f x + tensorMap F f y :=
  map_add (tensorMapAdd F f) x y

@[simp] lemma tensorMap_sub_right (f : A ⟶ A') (x y : B ⟶ B') :
    tensorMap F f (x - y) =
      tensorMap F f x - tensorMap F f y :=
  map_sub (tensorMapAdd F f) x y

@[simp] lemma tensorMap_neg_right (f : A ⟶ A') (x : B ⟶ B') :
    tensorMap F f (-x) =
      -tensorMap F f x :=
  map_neg (tensorMapAdd F f) x

@[simp] lemma tensorMap_nsmul_right (f : A ⟶ A') (n : ℕ) (x : B ⟶ B') :
    tensorMap F f (n • x) =
      n • tensorMap F f x :=
  map_nsmul (tensorMapAdd F f) n x

@[simp] lemma tensorMap_zsmul_right (f : A ⟶ A') (n : ℤ) (x : B ⟶ B') :
    tensorMap F f (n • x) =
      n • tensorMap F f x :=
  map_zsmul (tensorMapAdd F f) n x

lemma tensorMap_sum_right (f : A ⟶ A') {ι : Type*} (s : Finset ι) (φ : ι → (B ⟶ B')) :
    tensorMap F f (∑ a ∈ s, φ a) =
      ∑ a ∈ s, tensorMap F f (φ a) :=
  map_sum (tensorMapAdd F f) φ s

lemma Hom.Row.tensorMap {f : A ⟶ A'} {g : B ⟶ B'} {i j k l a b}
    (h : f.Row i j a) (h' : g.Row k l b) :
    (Cell.tensorMap F f g).Row (i,k) (j,l) (tensorZ F a b) where
  eq := by simp [h.eq, h'.eq]
  off := by
    rintro ⟨x,y⟩ e
    obtain rfl|hx := eq_or_ne x j
    · have hy : y ≠ l := ne_of_apply_ne (Prod.mk _) e
      simp [h'.off _ hy]
    · simp [h.off _ hx]

lemma Hom.Spot.tensorMap {f : A ⟶ A'} {g : B ⟶ B'} {i j k l a b}
    (h : f.Spot i j a) (h' : g.Spot k l b) :
    (Cell.tensorMap F f g).Spot (i,k) (j,l) (tensorZ F a b) where
  toRow := h.toRow.tensorMap F h'.toRow
  off' := by
    rintro ⟨x,y⟩ e
    obtain rfl|hx := eq_or_ne x i
    · have hy : y ≠ k := ne_of_apply_ne (Prod.mk _) e
      simp [h'.off' _ hy]
    · simp [h.off' _ hx]

@[implicit_reducible] def tensorFunctor : Cell C × Cell D ⥤ Cell E where
  obj p := tensor F p.1 p.2
  map f := tensorMap F f.1 f.2
  map_id _ := tensorMap_id ..
  map_comp _ _ := tensorMap_comp ..

@[simp] lemma tensorFunctor_obj (p : Cell C × Cell D) :
    (tensorFunctor F).obj p = tensor F p.1 p.2 := rfl

@[simp] lemma tensorFunctor_map {p q : Cell C × Cell D} (f : p ⟶ q) :
    (tensorFunctor F).map f = tensorMap F f.1 f.2 := rfl

def tensorIso (e : A ≅ A') (d : B ≅ B') :
    tensor F A B ≅ tensor F A' B' :=
  (tensorFunctor F).mapIso (e.prod d)

@[simp] lemma tensorIso_hom (e : A ≅ A') (d : B ≅ B') :
    (tensorIso F e d).hom = tensorMap F e.hom d.hom := rfl
@[simp] lemma tensorIso_inv (e : A ≅ A') (d : B ≅ B') :
    (tensorIso F e d).inv = tensorMap F e.inv d.inv := rfl

instance (f : A ⟶ A') (g : B ⟶ B') [IsIso f] [IsIso g] :
    IsIso (tensorMap F f g) :=
  (tensorIso F (asIso f) (asIso g)).isIso_hom

end Cell

/-! ### Compatibility with mapping cells -/

variable {C' D' E' : Type*} [Category* C'] [Category* D'] [Category* E']
  (U : C ⥤ C') (V : D ⥤ D') (W : E ⥤ E') (G : C' × D' ⥤ E')


lemma Cell.functor_prod_obj (p : C × D) :
    (U.prod V).obj p = (U.obj p.1, V.obj p.2) := rfl

attribute [local simp] Cell.functor_comp_obj Cell.functor_prod_obj

namespace ZArrow
variable {X X' : C} {Y Y' : D} (a : X ⟶ℤ X') (b : Y ⟶ℤ Y')

lemma tensorZ_naturality {F F' : C × D ⥤ E} (τ : F ⟶ F') :
    comp (of (τ.app (X,Y))) (tensorZ F' a b) = comp (tensorZ F a b) (of (τ.app (X',Y'))) := by
  induction a using FreeAbelianGroup.induction_on <;> try solve | simp [*]
  induction b using FreeAbelianGroup.induction_on <;> simp_all

lemma mapZ_tensorZ :
    mapZ W (tensorZ F a b) = tensorZ (F ⋙ W) a b := by
  induction a using FreeAbelianGroup.induction_on <;> try solve | simp [*]
  induction b using FreeAbelianGroup.induction_on <;> simp_all

lemma tensorZ_mapZ :
    tensorZ G (mapZ U a) (mapZ V b) = tensorZ (U.prod V ⋙ G) a b := by
  induction a using FreeAbelianGroup.induction_on <;> try solve | simp [-mapZ_of, *]
  induction b using FreeAbelianGroup.induction_on <;> simp_all
end ZArrow

namespace Cell
open ZArrow
variable (A : Cell C) (B : Cell D) {A' : Cell C} {B' : Cell D}

lemma mapZ_parity (i j : A.ι) :
    mapZ U (A.parity i j) = (A.map U).parity i j := by simp [parity]

lemma mapZ_delta' (i j : A.ι) :
    mapZ U (delta A.X i j) = delta (A.map U).X i j := by simp

section
variable {F F' F'' : C × D ⥤ E}

def tensorTrans (τ : F ⟶ F') : tensor F A B ⟶ tensor F' A B :=
  diag (Equiv.refl _) (fun i => of (τ.app (A.X i.1, B.X i.2))) (by simp)
    (by intro i j; simp [tensor_d, tensorZ_naturality])

lemma tensorTrans_spot (τ : F ⟶ F') (i) :
    (tensorTrans A B τ).Spot i i (of (τ.app (A.X i.1, B.X i.2))) :=
  diag_spot ..

@[simp] lemma tensorTrans_id (F : C × D ⥤ E) :
    tensorTrans A B (𝟙 F) = 𝟙 _ :=
  Hom.ext fun i => (tensorTrans_spot A B _ i).compare (.id i) rfl

@[simp] lemma tensorTrans_comp (τ : F ⟶ F') (σ : F' ⟶ F'') :
    tensorTrans A B (τ ≫ σ) = tensorTrans A B τ ≫ tensorTrans A B σ :=
  Hom.ext fun i => (tensorTrans_spot A B (τ ≫ σ) i).compare
    ((tensorTrans_spot A B τ i).comp (tensorTrans_spot A B σ i)) (by simp)

@[simps hom inv] def tensorNatIso (e : F ≅ F') : tensor F A B ≅ tensor F' A B where
  hom := tensorTrans A B e.hom
  inv := tensorTrans A B e.inv
  hom_inv_id := by rw [← tensorTrans_comp, e.hom_inv_id, tensorTrans_id]
  inv_hom_id := by rw [← tensorTrans_comp, e.inv_hom_id, tensorTrans_id]

instance (τ : F ⟶ F') [IsIso τ] : IsIso (tensorTrans A B τ) :=
  (tensorNatIso A B (asIso τ)).isIso_hom

variable {A B}

@[reassoc] lemma tensorTrans_naturality (τ : F ⟶ F') (f : A ⟶ A') (g : B ⟶ B') :
    tensorMap F f g ≫ tensorTrans A' B' τ = tensorTrans A B τ ≫ tensorMap F' f g := by
  ext i j
  rw [(tensorTrans_spot A' B' τ j).pre, (tensorTrans_spot A B τ i).post]
  simp [tensorZ_naturality]

end

def mapTensorIso : (tensor F A B).map W ≅ tensor (F ⋙ W) A B :=
  sameIso _ (fun _ => rfl) (by
    intro i j
    simp [tensor_d, mapZ_tensorZ])

def tensorMapMapIso :
    tensor G (A.map U) (B.map V) ≅ tensor (U.prod V ⋙ G) A B :=
  sameIso _ (fun _ => rfl) (by
    intro i j
    rw [tensor_d, ← tensorZ_mapZ, ← tensorZ_mapZ]
    simp [parity])

@[simp] lemma tensorMapMapIso_hom_f :
    (tensorMapMapIso U V G A B).hom.f = delta (tensor G (A.map U) (B.map V)).X := rfl

lemma tensorMapMapIso_hom_spot (i) :
    (tensorMapMapIso U V G A B).hom.Spot i i (of (𝟙 ((tensor G (A.map U) (B.map V)).X i))) :=
  ⟨⟨by simp, fun _ h => by simp [Ne.symm h]⟩, fun _ h => by simp [h]⟩

@[simp] lemma tensorMapMapIso_inv_f :
    (tensorMapMapIso U V G A B).inv.f = delta (tensor G (A.map U) (B.map V)).X := rfl

lemma tensorMapMapIso_inv_spot (i) :
    (tensorMapMapIso U V G A B).inv.Spot i i (of (𝟙 ((tensor G (A.map U) (B.map V)).X i))) :=
  ⟨⟨by simp, fun _ h => by simp [Ne.symm h]⟩, fun _ h => by simp [h]⟩

@[simp] lemma mapTensorIso_hom_f :
    (mapTensorIso F W A B).hom.f = delta (tensor (F ⋙ W) A B).X := rfl

lemma mapTensorIso_hom_spot (i) :
    (mapTensorIso F W A B).hom.Spot i i (of (𝟙 ((tensor (F ⋙ W) A B).X i))) :=
  ⟨⟨by simp, fun _ h => by simp [Ne.symm h]⟩, fun _ h => by simp [h]⟩

@[simp] lemma mapTensorIso_inv_f :
    (mapTensorIso F W A B).inv.f = delta (tensor (F ⋙ W) A B).X := rfl

lemma mapTensorIso_inv_spot (i) :
    (mapTensorIso F W A B).inv.Spot i i (of (𝟙 ((tensor (F ⋙ W) A B).X i))) :=
  ⟨⟨by simp, fun _ h => by simp [Ne.symm h]⟩, fun _ h => by simp [h]⟩

variable {A B}

@[reassoc] lemma mapTensorIso_naturality (f : A ⟶ A') (g : B ⟶ B') :
    mapMap W (tensorMap F f g) ≫ (mapTensorIso F W A' B').hom =
      (mapTensorIso F W A B).hom ≫ tensorMap (F ⋙ W) f g := by
  ext i j
  rw [(mapTensorIso_hom_spot F W A' B' j).pre, (mapTensorIso_hom_spot F W A B i).post]
  simp [mapZ_tensorZ]

@[reassoc] lemma tensorMapMapIso_naturality (f : A ⟶ A') (g : B ⟶ B') :
    tensorMap G (mapMap U f) (mapMap V g) ≫ (tensorMapMapIso U V G A' B').hom =
      (tensorMapMapIso U V G A B).hom ≫ tensorMap (U.prod V ⋙ G) f g := by
  ext i j
  rw [(tensorMapMapIso_hom_spot U V G A' B' j).pre, (tensorMapMapIso_hom_spot U V G A B i).post]
  simp [tensorZ_mapZ]

variable (A B) {F U V W G}

/-- A lax comparison of tensors. -/
def tensorComparison (τ : U.prod V ⋙ G ⟶ F ⋙ W) :
    tensor G (A.map U) (B.map V) ⟶ (tensor F A B).map W :=
  (tensorMapMapIso U V G A B).hom ≫ tensorTrans A B τ ≫ (mapTensorIso F W A B).inv

def tensorComparisonIso (e : U.prod V ⋙ G ≅ F ⋙ W) :
    tensor G (A.map U) (B.map V) ≅ (tensor F A B).map W :=
  tensorMapMapIso U V G A B ≪≫ tensorNatIso A B e ≪≫ (mapTensorIso F W A B).symm

@[simp] lemma tensorComparisonIso_hom (e : U.prod V ⋙ G ≅ F ⋙ W) :
    (tensorComparisonIso A B e).hom = tensorComparison A B e.hom := rfl

instance (τ : U.prod V ⋙ G ⟶ F ⋙ W) [IsIso τ] : IsIso (tensorComparison A B τ) :=
  (tensorComparisonIso A B (asIso τ)).isIso_hom

lemma tensorComparison_spot (τ : U.prod V ⋙ G ⟶ F ⋙ W) (i) :
    (tensorComparison A B τ).Spot i i (of (τ.app (A.X i.1, B.X i.2))) :=
  ((tensorMapMapIso_hom_spot U V G A B i).comp
    ((tensorTrans_spot A B τ i).comp (mapTensorIso_inv_spot F W A B i))).congr (by simp)

lemma tensorComparisonIso_inv_spot (e : U.prod V ⋙ G ≅ F ⋙ W) (i) :
    (tensorComparisonIso A B e).inv.Spot i i (of (e.inv.app (A.X i.1, B.X i.2))) :=
  Hom.Spot.inverse (tensorComparison_spot A B e.hom i) _ (by simp) (by simp)

variable {A B}

@[reassoc] lemma tensorComparison_naturality (τ : U.prod V ⋙ G ⟶ F ⋙ W)
    (f : A ⟶ A') (g : B ⟶ B') :
    tensorMap G (mapMap U f) (mapMap V g) ≫ tensorComparison A' B' τ =
      tensorComparison A B τ ≫ mapMap W (tensorMap F f g) := by
  unfold tensorComparison
  rw [tensorMapMapIso_naturality_assoc, tensorTrans_naturality_assoc]
  rw [← cancel_mono (mapTensorIso F W A' B').hom]
  simp [mapTensorIso_naturality]

/-! ### Unit factors -/

attribute [local implicit_reducible] CategoryTheory.Prod.sectL CategoryTheory.Prod.sectR

variable (F)

lemma tensorZ_sectL {X X' : C} (Y : D) (a : X ⟶ℤ X') :
    tensorZ F a (of (𝟙 Y)) = mapZ (sectL C Y ⋙ F) a := by
  induction a using FreeAbelianGroup.induction_on <;> simp_all

lemma tensorZ_sectR (X : C) {Y Y' : D} (b : Y ⟶ℤ Y') :
    tensorZ F (of (𝟙 X)) b = mapZ (sectR X D ⋙ F) b := by
  induction b using FreeAbelianGroup.induction_on <;> simp_all


@[local simp] lemma sectL_obj (X : C) (Y : D) : (sectL C Y).obj X = (X,Y) := rfl
@[local simp] lemma sectR_obj (X : C) (Y : D) : (sectR X D).obj Y = (X,Y) := rfl

@[local simp] lemma punitProd_apply {ι : Type} (p : Unit × ι) :
    Equiv.punitProd ι p = p.2 := rfl
@[local simp] lemma prodPUnit_apply {ι : Type} (p : ι × Unit) :
    Equiv.prodPUnit ι p = p.1 := rfl

def tensorSingleLeft (X : C) (B : Cell D) :
    tensor F (single X) B ≅ B.map (sectR X D ⋙ F) :=
  diagIso (Equiv.punitProd _) (fun _ => of (𝟙 _)) (fun _ => of (𝟙 _))
    (by simp)
    (by rintro ⟨⟨⟩,_⟩ ⟨⟨⟩,_⟩; simp [tensor_d, tensorZ_sectR]) (by simp) (by simp)

def tensorSingleRight (A : Cell C) (Y : D) :
    tensor F A (single Y) ≅ A.map (sectL C Y ⋙ F) :=
  diagIso (Equiv.prodPUnit _) (fun _ => of (𝟙 _)) (fun _ => of (𝟙 _))
    (by simp)
    (by rintro ⟨_,⟨⟩⟩ ⟨_,⟨⟩⟩; simp [tensor_d, tensorZ_sectL]) (by simp) (by simp)

variable (X : C) (Y : D) (A B)

lemma tensorSingleLeft_hom_spot (B : Cell D) (i : B.ι) :
    (tensorSingleLeft F X B).hom.Spot ((),i) i
      (of (𝟙 (F.obj (X, B.X i)))) := by
  unfold tensorSingleLeft
  exact diagIso_hom_spot ..

lemma tensorSingleLeft_inv_spot (B : Cell D) (i : B.ι) :
    (tensorSingleLeft F X B).inv.Spot i ((),i)
      (of (𝟙 (F.obj (X, B.X i)))) := by
  exact Hom.Spot.inverse (tensorSingleLeft_hom_spot ..) _ (by simp) (by simp)

lemma tensorSingleRight_hom_spot (i : A.ι) :
    (tensorSingleRight F A Y).hom.Spot (i,()) i
      (of (𝟙 (F.obj (A.X i, Y)))) := by
  unfold tensorSingleRight
  exact diagIso_hom_spot ..

lemma tensorSingleRight_inv_spot (i : A.ι) :
    (tensorSingleRight F A Y).inv.Spot i (i,())
      (of (𝟙 (F.obj (A.X i, Y)))) := by
  exact Hom.Spot.inverse (tensorSingleRight_hom_spot ..) _ (by simp) (by simp)

variable {A B}

@[reassoc] lemma tensorSingleLeft_naturality (g : B ⟶ B') :
    tensorMap F (𝟙 _) g ≫ (tensorSingleLeft F X B').hom =
      (tensorSingleLeft F X B).hom ≫ mapMap _ g := by
  ext ⟨⟨⟩,i⟩ j
  rw [(tensorSingleLeft_hom_spot F X B' j).pre, (tensorSingleLeft_hom_spot F X B i).post]
  simp [tensorZ_sectR]

@[reassoc] lemma tensorSingleRight_naturality (f : A ⟶ A') :
    tensorMap F f (𝟙 _) ≫ (tensorSingleRight F A' Y).hom =
      (tensorSingleRight F A Y).hom ≫ mapMap _ f := by
  ext ⟨i,⟨⟩⟩ j
  rw [(tensorSingleRight_hom_spot F A' Y j).pre, (tensorSingleRight_hom_spot F A Y i).post]
  simp [tensorZ_sectL]

def tensorSingleIso : tensor F (single X) (single Y) ≅ single (F.obj (X,Y)) :=
  tensorSingleLeft F X (single Y) ≪≫ mapSingleIso _ _

@[simp] lemma tensorSingleIso_hom_f (i j) :
    (tensorSingleIso F X Y).hom.f i j = of (𝟙 (F.obj (X,Y))) := by
  rcases i with ⟨⟨⟩,i⟩
  rw [tensorSingleIso, Iso.trans_hom, (tensorSingleLeft_hom_spot F X (single Y) i).post]
  simp

@[simp] lemma tensorSingleIso_inv_f (i j) :
    (tensorSingleIso F X Y).inv.f i j = of (𝟙 (F.obj (X,Y))) := by
  rcases j with ⟨⟨⟩,j⟩
  rw [tensorSingleIso, Iso.trans_inv, (tensorSingleLeft_inv_spot F X (single Y) j).pre]
  simp

lemma tensorSingleIso_hom_spot (i j) :
    (tensorSingleIso F X Y).hom.Spot i j (of (𝟙 (F.obj (X,Y)))) :=
  ⟨⟨by simp, fun _ h => (h rfl).elim⟩,
    fun x h => (h (by cases x; cases i; rfl)).elim⟩

variable {X Y} {X' : C} {Y' : D}

@[reassoc] lemma tensorSingleIso_naturalityZ (f : X ⟶ℤ X') (g : Y ⟶ℤ Y') :
    tensorMap F (singleZ f) (singleZ g) ≫ (tensorSingleIso F X' Y').hom =
      (tensorSingleIso F X Y).hom ≫ singleZ (tensorZ F f g) := by
  ext; simp [comp_f]

@[reassoc] lemma tensorSingleIso_naturality (f : X ⟶ X') (g : Y ⟶ Y') :
    tensorMap F (singleMap f) (singleMap g) ≫ (tensorSingleIso F X' Y').hom =
      (tensorSingleIso F X Y).hom ≫ singleMap (F.map (f ×ₘ g)) := by
  simpa using tensorSingleIso_naturalityZ F (of f) (of g)

end Cell
end OAI.NumberTheory.Transcendence
