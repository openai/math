module

public import OAI.NumberTheory.Transcendence.Curves.DG.Cone
public import OAI.NumberTheory.Transcendence.MixedTate.Cell.Tensor

/-!
# DG functors from tensors

`mapDG`, `tensorRightDG`, `tensorLeftDG`.
Matrix calculus: `Mat.bare` unsigned Kronecker; `wkR` tensors with
an identity on the right, `wkL` with an identity on the left (incorporating
Koszul signs). Interchange.
-/

@[expose] public section
noncomputable section

open CategoryTheory
namespace OAI.NumberTheory.Transcendence.Cell
variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
variable {A A' A'' : Cell C} {B B' B'' : Cell D}

open ZArrow

section

variable (G : C ⥤ D)

@[implicit_reducible]
def mapDG : DGF C D where
  obj A := A.map G
  map m := ⟨fun i j => mapZ G (m.f i j)⟩
  degree d := by intro i j h; simp [d i j h]
  map_ident _ := by ext; simp
  map_comp f g := by ext; simp [Mat.comp_f, mapZ_sum]
  map_add f g := by ext; simp
  map_bd f := by ext; simp [Mat.bd, Mat.comp_f, mapZ_sum]

@[simp] lemma mapDG_obj : (mapDG G).obj A = A.map G := rfl

@[simp] lemma mapDG_map_f (m : Mat A A') (i j) :
    ((mapDG G).map m).f i j = mapZ G (m.f i j) := rfl

@[simp] lemma mapDG_mapHom (f : A ⟶ A') :
    (mapDG G).mapHom f = mapMap G f := rfl

lemma mapDG_shiftIso (n : ℤ) : (mapDG G).shiftIso A n = mapShiftIso A G n := by
  apply Iso.ext
  apply Hom.mat_injective
  rw [DGF.shiftIso_hom_mat]
  ext
  simp [Mat.comp_f]

lemma mapDG_coneIso (f : A ⟶ A') : (mapDG G).coneIso f = mapConeIso G f := by
  apply Iso.ext
  apply Hom.mat_injective
  apply (mapDG G).conePreExt f
  · rw [DGF.lo_coneIso]
    ext i (j|j) <;> simp [Mat.comp_f, Fintype.sum_sum_type]
  · rw [DGF.hi_coneIso]
    ext i (j|j) <;> simp [Mat.comp_f, Fintype.sum_sum_type]

end

lemma Hom.Row.mat_post {f : A ⟶ A'} {i j a} (h : f.Row i j a) (m : Mat A' A'') (k) :
    (f.mat ≫ₘ m).f i k = ZArrow.comp a (m.f j k) := by
  rw [Mat.comp_f, Fintype.sum_eq_single j (fun _ e => by simp [h.off _ e])]
  rw [Hom.mat_f, h.eq]

lemma Hom.Spot.mat_pre {f : A ⟶ A'} {i j a} (h : f.Spot i j a) (m : Mat A'' A) (k) :
    (m ≫ₘ f.mat).f k j = ZArrow.comp (m.f k i) a := by
  rw [Mat.comp_f, Fintype.sum_eq_single i (fun _ e => by simp [h.off' _ e])]
  rw [Hom.mat_f, h.eq]

lemma mapTrans_natural {F G : C ⥤ D} (τ : F ⟶ G) :
    DGF.Natural (mapDG F) (mapDG G) (fun X => X.mapTrans τ) := by
  intro X Y m
  ext i j
  rw [(mapTrans_spot Y τ j).mat_pre, (mapTrans_spot X τ i).toRow.mat_post]
  exact naturality _ _

attribute [local simp] Cell.functor_comp_obj Cell.functor_id_obj

lemma mapIdIso_natural :
    DGF.Natural (mapDG (𝟭 C)) (DGF.id C) (fun X => X.mapIdIso.hom) := by
  intro X Y m; ext; simp [Mat.comp_f]

lemma mapCompIso_natural (F : C ⥤ D) (G : D ⥤ E) :
    DGF.Natural (mapDG (F ⋙ G)) ((mapDG F).comp (mapDG G))
      (fun X => (X.mapCompIso F G).hom) := by
  intro X Y m; ext; simp [Mat.comp_f]

lemma mat_iso_hom_inv (e : A ≅ A') :
    e.hom.mat ≫ₘ e.inv.mat = Mat.ident _ :=
  congrArg Hom.mat e.hom_inv_id

lemma mat_iso_inv_hom (e : A ≅ A') :
    e.inv.mat ≫ₘ e.hom.mat = Mat.ident _ :=
  congrArg Hom.mat e.inv_hom_id

lemma DGF.Natural.inv {F G : DGF C D} (e : ∀ X, F.obj X ≅ G.obj X)
    (h : Natural F G (fun X => (e X).hom)) :
    Natural G F (fun X => (e X).inv) := by
  intro X Y m
  rw [← Mat.ident_comp (G.map m), ← mat_iso_inv_hom (e X)]
  rw [Mat.assoc _ _ (G.map m), ← h m]; simp [mat_iso_hom_inv]

variable (F : C × D ⥤ E)

namespace Mat

def bare (f : Mat A A') (g : Mat B B') : Mat (tensor F A B) (tensor F A' B') :=
  ⟨fun i j => tensorZ F (f.f i.1 j.1) (g.f i.2 j.2)⟩

@[simp] lemma bare_f (f : Mat A A') (g : Mat B B') (i j) :
    (bare F f g).f i j = tensorZ F (f.f i.1 j.1) (g.f i.2 j.2) := rfl

@[simp] lemma bare_ident :
    bare F (ident A) (ident B) = ident (tensor F A B) :=
  congrArg Hom.mat (tensorMap_id F A B)

lemma bare_comp (f : Mat A A') (g : Mat B B') (f' : Mat A' A'') (g' : Mat B' B'') :
    bare F f g ≫ₘ bare F f' g' = bare F (f ≫ₘ f') (g ≫ₘ g') := by
  ext
  simp only [comp_f, bare_f, tensor_ι, tensor_X, Fintype.sum_prod_type]
  rw [tensorZ_mcomp]

variable {m n : ℤ} {f : Mat A A'} {g : Mat B B'}

lemma Degree.bare (df : f.Degree m) (dg : g.Degree n) :
    (Mat.bare F f g).Degree (m+n) := by
  intro i j h
  rw [tensor_deg, tensor_deg] at h
  by_cases e : A'.deg j.1 - A.deg i.1 = m
  · simp [dg i.2 j.2 (by omega)]
  · simp [df i.1 j.1 e]

@[simp] lemma bare_ε (f : Mat A A') (g : Mat B B') (n : ℤ) :
    (bare F f g).ε n = bare F (f.ε n) (g.ε n) := by
  ext i j
  rw [bare_f, ε_f, ε_f, ε_f, tensorZ_zsmul_left, tensorZ_zsmul_right, ← mul_smul, ← Cx.sign_add,
    ← add_mul, ← add_sub_add_comm]
  rfl

/-- Koszul parity operator. -/
def parity (A : Cell C) (n : ℤ) : Mat A A :=
  ⟨fun i j => Cx.sign (A.deg i * n) • delta A.X i j⟩

lemma parity_f (n : ℤ) (i j) :
    (parity A n).f i j = Cx.sign (A.deg i * n) • delta A.X i j := rfl

lemma parity_f' (n : ℤ) (i j) :
    (parity A n).f i j = Cx.sign (A.deg j * n) • delta A.X i j := by
  rw [parity_f]
  obtain rfl | h := eq_or_ne i j <;> simp [*]

lemma parity_comp_f (f : Mat A A') (n : ℤ) (i j) :
    (parity A n ≫ₘ f).f i j = Cx.sign (A.deg i * n) • f.f i j := by
  simp [comp_f, parity_f, ← Finset.smul_sum]

lemma comp_parity_f (f : Mat A A') (n : ℤ) (i j) :
    (f ≫ₘ parity A' n).f i j = Cx.sign (A'.deg j * n) • f.f i j := by
  simp [comp_f, parity_f', ← Finset.smul_sum]

@[simp] lemma parity_zero : parity A 0 = ident A := by ext; simp [parity_f]

lemma parity_comp (n n' : ℤ) : parity A n ≫ₘ parity A n' = parity A (n+n') := by
  ext
  rw [parity_comp_f, parity_f, parity_f, ← mul_smul, ← Cx.sign_add, ← mul_add]

lemma parity_neg (n : ℤ) : parity A (-n) = parity A n := by ext; simp [parity_f]

lemma comp_parity (f : Mat A A') (n : ℤ) :
    f ≫ₘ parity A' n = parity A n ≫ₘ f.ε n := by
  ext
  rw [comp_parity_f, parity_comp_f, ε_f, ← mul_smul, ← Cx.sign_add, ← add_mul, add_sub_cancel]

lemma degree_parity (n : ℤ) : (parity A n).Degree 0 := by
  intro i j h
  simp [parity_f, show i ≠ j from fun e => h (by rw [e, sub_self])]

/-- Whisker on the right. -/
def wkR (f : Mat A A') (B : Cell D) := bare F f (ident B)

/-- Whisker on the left. -/
def wkL (A : Cell C) (g : Mat B B') : Mat (tensor F A B) (tensor F A B') :=
  ⟨fun i j => tensorZ F (delta A.X i.1 j.1) ((g.ε (A.deg i.1)).f i.2 j.2)⟩

lemma wkL_f (g : Mat B B') (i j) :
    (wkL F A g).f i j = tensorZ F (delta A.X i.1 j.1) ((g.ε (A.deg i.1)).f i.2 j.2) := rfl

lemma Degree.wkR (h : f.Degree m) : (wkR F f B).Degree m :=
  (h.bare F degree_ident).of_eq (add_zero _)

lemma Degree.wkL_eq (h : g.Degree n) : wkL F A g = Mat.bare F (parity A n) g := by
  ext i j
  rw [wkL_f, h.ε_eq, zsmul_f, bare_f, parity_f, tensorZ_zsmul_right, tensorZ_zsmul_left, mul_comm]

lemma Degree.wkL (h : g.Degree n) : (wkL F A g).Degree n := by
  rw [h.wkL_eq]
  exact ((degree_parity n).bare F h).of_eq (zero_add _)

lemma wkR_ident : wkR F (ident A) B = ident _ := bare_ident F

lemma wkL_ident : wkL F A (ident B) = ident _ := by
  rw [degree_ident.wkL_eq, parity_zero, bare_ident]

lemma wkR_add (f f' : Mat A A') : wkR F (f+f') B = wkR F f B + wkR F f' B := by
  ext; simp [wkR]

lemma wkL_add (g g' : Mat B B') : wkL F A (g+g') = wkL F A g + wkL F A g' := by
  ext; simp [wkL_f]

lemma wkR_sub (f f' : Mat A A') : wkR F (f-f') B = wkR F f B - wkR F f' B := by
  ext; simp [wkR]

lemma wkL_sub (g g' : Mat B B') : wkL F A (g-g') = wkL F A g - wkL F A g' := by
  ext; simp [wkL_f]

lemma wkR_ε (f : Mat A A') (k : ℤ) :
    (wkR F f B).ε k = wkR F (f.ε k) B := by simp [wkR]

lemma wkL_ε (g : Mat B B') (k : ℤ) :
    (wkL F A g).ε k = wkL F A (g.ε k) := by
  induction g using by_degree with
  | add x y h₁ h₂ => simp [wkL_add, h₁, h₂]
  | homog x n d =>
    rw [d.wkL_eq, (d.ε k).wkL_eq, bare_ε, (degree_parity n).ε_eq_self]

lemma wkR_comp (f : Mat A A') (f' : Mat A' A'') :
    wkR F (f ≫ₘ f') B = wkR F f B ≫ₘ wkR F f' B := by
  rw [wkR, wkR, wkR, bare_comp, ident_comp]

lemma wkL_comp (g : Mat B B') (g' : Mat B' B'') :
    wkL F A (g ≫ₘ g') = wkL F A g ≫ₘ wkL F A g' := by
  induction g using by_degree with
  | add x y h₁ h₂ => simp [wkL_add, h₁, h₂]
  | homog x n d =>
    induction g' using by_degree with
    | add x y h₁ h₂ => simp [wkL_add, h₁, h₂]
    | homog y m e =>
      rw [(d.comp e).wkL_eq, d.wkL_eq, e.wkL_eq, bare_comp, parity_comp]

lemma exchangeL (f : Mat A A') (h : g.Degree n) :
    wkR F f B ≫ₘ wkL F A' g = wkL F A g ≫ₘ wkR F (f.ε n) B' := by
  rw [h.wkL_eq, h.wkL_eq, wkR, wkR, bare_comp, bare_comp, comp_parity, ident_comp, comp_ident]

lemma exchangeR (h : f.Degree m) (g : Mat B B') :
    wkR F f B ≫ₘ wkL F A' g = wkL F A (g.ε m) ≫ₘ wkR F f B' := by
  induction g using by_degree with
  | add x y h₁ h₂ => simp [wkL_add, h₁, h₂]
  | homog x n d =>
    rw [exchangeL F _ d, ← wkR_ε, ← wkL_ε,
      (h.wkR F).ε_eq, (d.wkL F).ε_eq, mul_comm m n, comp_zsmul, zsmul_comp]

lemma differential_tensor : (tensor F A B).differential =
    wkR F A.differential B + wkL F A B.differential := by
  rw [(degree_differential _).wkL_eq, parity_neg, wkR]
  ext
  rw [add_f, differential_f, tensor_d, bare_f, bare_f, parity_f, mul_one]
  rfl

lemma wkR_bd (f : Mat A A') : (wkR F f B).bd = wkR F f.bd B := by
  simp only [bd, differential_tensor, wkR_ε, wkR_sub, wkR_comp, comp_add, add_comp]
  rw [exchangeL F f (degree_differential _), ε_neg, add_sub_add_right_eq_sub]

lemma wkL_bd (g : Mat B B') : (wkL F A g).bd = wkL F A g.bd := by
  simp only [bd, differential_tensor, wkL_ε, wkL_sub, wkL_comp, comp_add, add_comp]
  rw [exchangeR F (degree_differential _) _, ε_neg, ε_self, add_sub_add_left_eq_sub]

end Mat

@[implicit_reducible]
def tensorRightDG (B : Cell D) : DGF C E where
  obj A := tensor F A B
  map m := Mat.wkR F m B
  degree h := h.wkR F
  map_ident _ := Mat.wkR_ident F
  map_add := Mat.wkR_add F
  map_comp := Mat.wkR_comp F
  map_bd m := (Mat.wkR_bd F m).symm

@[implicit_reducible]
def tensorLeftDG (A : Cell C) : DGF D E where
  obj B := tensor F A B
  map m := Mat.wkL F A m
  degree h := h.wkL F
  map_ident _ := Mat.wkL_ident F
  map_add := Mat.wkL_add F
  map_comp := Mat.wkL_comp F
  map_bd m := (Mat.wkL_bd F m).symm

@[simp] lemma tensorRightDG_obj : (tensorRightDG F B).obj A = tensor F A B := rfl

@[simp] lemma tensorLeftDG_obj : (tensorLeftDG F A).obj B = tensor F A B := rfl

lemma tensorRightDG_map (m : Mat A A') : (tensorRightDG F B).map m = Mat.wkR F m B := rfl

@[simp] lemma tensorRightDG_map_f (m : Mat A A') (i j) :
    ((tensorRightDG F B).map m).f i j = tensorZ F (m.f i.1 j.1) (delta B.X i.2 j.2) := rfl

lemma tensorLeftDG_map (m : Mat B B') : (tensorLeftDG F A).map m = Mat.wkL F A m := rfl

lemma tensorMap_mat (f : A ⟶ A') (g : B ⟶ B') :
    (tensorMap F f g).mat = Mat.bare F f.mat g.mat := rfl

lemma wkR_mat (f : A ⟶ A') : Mat.wkR F f.mat B = (tensorMap F f (𝟙 _)).mat := rfl

lemma wkL_mat (g : B ⟶ B') : Mat.wkL F A g.mat = (tensorMap F (𝟙 _) g).mat := by
  rw [g.degree_mat.wkL_eq, Mat.parity_zero]
  rfl

@[simp] lemma tensorRightDG_mapHom (f : A ⟶ A') :
    (tensorRightDG F B).mapHom f = tensorMap F f (𝟙 _) := rfl

@[simp] lemma tensorLeftDG_mapHom (g : B ⟶ B') :
    (tensorLeftDG F A).mapHom g = tensorMap F (𝟙 _) g :=
  Hom.mat_injective (wkL_mat F _)

lemma natural_tensorRight (g : B ⟶ B') :
    DGF.Natural (tensorRightDG F B) (tensorRightDG F B')
      (fun A => tensorMap F (𝟙 A) g) := by
  intro X Y m
  rw [← wkL_mat, ← wkL_mat, tensorRightDG_map, tensorRightDG_map,
    Mat.exchangeL F _ g.degree_mat, Mat.ε_zero]

lemma natural_tensorLeft (f : A ⟶ A') :
    DGF.Natural (tensorLeftDG F A) (tensorLeftDG F A')
      (fun B => tensorMap F f (𝟙 B)) := by
  intro X Y m
  rw [← wkR_mat, ← wkR_mat, tensorLeftDG_map, tensorLeftDG_map,
    Mat.exchangeR F f.degree_mat, Mat.ε_zero]

lemma Homotopic.tensor_left {f g : A ⟶ A'} (h : Homotopic f g) (k : B ⟶ B') :
    Homotopic (tensorMap F f k) (tensorMap F g k) := by
  simpa [tensorMap_comp_tensorMap] using
    ((tensorRightDG F B).homotopic h).comp_right (tensorMap F (𝟙 _) k)

lemma Homotopic.tensor_right {f g : B ⟶ B'} (h : Homotopic f g) (k : A ⟶ A') :
    Homotopic (tensorMap F k f) (tensorMap F k g) := by
  simpa [tensorMap_comp_tensorMap] using
    ((tensorLeftDG F A).homotopic h).comp_right (tensorMap F k (𝟙 _))

lemma Homotopic.tensor {f g : A ⟶ A'} {f' g' : B ⟶ B'}
    (h : Homotopic f g) (h' : Homotopic f' g') :
    Homotopic (tensorMap F f f') (tensorMap F g g') :=
  (h.tensor_left F _).trans (h'.tensor_right F _)

attribute [local implicit_reducible] Prod.sectL

lemma natural_tensorSingleRight (Y : D) :
    DGF.Natural (tensorRightDG F (single Y)) (mapDG (Prod.sectL C Y ⋙ F))
      (fun X => (tensorSingleRight F X Y).hom) := by
  intro X X' m
  ext ⟨i, ⟨⟩⟩ j
  rw [(tensorSingleRight_hom_spot F _ _ j).mat_pre,
    (tensorSingleRight_hom_spot F _ _ i).toRow.mat_post]
  rw [tensorRightDG_map_f, delta_self, tensorZ_sectL, mapDG_map_f]
  exact (comp_id (mapZ (Prod.sectL C Y ⋙ F) (m.f i j))).trans (id_comp _).symm

end OAI.NumberTheory.Transcendence.Cell
