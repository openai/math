module

public import OAI.NumberTheory.Transcendence.MixedTate.Cell.YonedaOps
public import OAI.NumberTheory.Transcendence.Curves.DG.Cone
public import OAI.NumberTheory.Transcendence.MixedTate.Tri.Homotopy
public import Mathlib.CategoryTheory.Quotient.Preadditive
public import Mathlib.CategoryTheory.Shift.Quotient
public import Mathlib.CategoryTheory.Triangulated.Functor

/-!
# The triangulated homotopy category of cells

`Cell.HCell`: cells modulo homotopy. Distinguished triangles
are **exactly** cone triangles up to isomorphism.

Proof of triangulation: full subcategory inclusion in the
homotopy category of presheaf complexes.

Also DG functor compatibility with shifts and cones.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Cell

open CategoryTheory Limits Pretriangulated

universe v u v' u'

variable {C : Type u} [Category.{v} C] {A B : Cell C}

lemma isZero_empty (C : Type u) [Category.{v} C] : IsZero (empty C) :=
  (IsZero.iff_id_eq_zero _).mpr (Subsingleton.elim ..)

instance : HasZeroObject (Cell C) := ⟨⟨_, isZero_empty C⟩⟩

/-! ## Shift coherence -/

open ZArrow (delta comp_delta)

attribute [local simp] functor_id_obj functor_comp_obj

def shiftingZero : shifting C 0 ≅ 𝟭 _ :=
  NatIso.ofComponents (fun A => shiftZeroIso A)
    (fun f => by ext; simp [comp_f])

def shiftingAdd (m n : ℤ) : shifting C (m+n) ≅ shifting C m ⋙ shifting C n :=
  NatIso.ofComponents (fun A => shiftAddIso A m n)
    (fun f => by ext; simp [comp_f])

lemma shiftingZero_hom : shiftingZero.hom.app A = A.shiftZeroIso.hom := rfl
lemma shiftingZero_inv : shiftingZero.inv.app A = A.shiftZeroIso.inv := rfl

lemma shiftingAdd_hom (m n) : (shiftingAdd m n).hom.app A = (A.shiftAddIso m n).hom := rfl
lemma shiftingAdd_inv (m n) : (shiftingAdd m n).inv.app A = (A.shiftAddIso m n).inv := rfl

attribute [local simp] shiftingZero_hom shiftingZero_inv shiftingAdd_hom shiftingAdd_inv

lemma eqToHom_shift_f {m n : ℤ} (h : m = n) :
    (eqToHom (congrArg A.shift h)).f = delta A.X := by subst n; rfl

@[implicit_reducible]
def shiftCore : ShiftMkCore (Cell C) ℤ where
  F := shifting C
  zero := shiftingZero
  add := shiftingAdd
  assoc_hom_app a b c X := by ext; simp [comp_f, eqToHom_shift_f (add_assoc a b c)]
  zero_add_hom_app a X := by ext; simp [comp_f, eqToHom_shift_f (zero_add a)]
  add_zero_hom_app a X := by ext; simp [comp_f, eqToHom_shift_f (add_zero a)]

instance : HasShift (Cell C) ℤ := hasShiftMk _ _ shiftCore

instance (n : ℤ) : (shiftFunctor (Cell C) n).Additive where
  map_add := rfl

lemma shiftFunctor_obj (n : ℤ) : A⟦n⟧ = A.shift n := rfl
lemma shiftFunctor_map (f : A ⟶ B) (n : ℤ) : f⟦n⟧' = shiftMap f n := rfl

lemma shiftFunctorZero_hom :
    (shiftFunctorZero _ ℤ).hom.app A = A.shiftZeroIso.hom := by
  rw [ShiftMkCore.shiftFunctorZero_eq shiftCore]
  rfl

lemma shiftFunctorZero_inv :
    (shiftFunctorZero _ ℤ).inv.app A = A.shiftZeroIso.inv := by
  rw [ShiftMkCore.shiftFunctorZero_eq shiftCore]
  rfl

lemma shiftFunctorAdd_hom (m n : ℤ) :
    (shiftFunctorAdd _ m n).hom.app A = (A.shiftAddIso m n).hom := by
  rw [ShiftMkCore.shiftFunctorAdd_eq shiftCore]
  rfl

lemma shiftFunctorAdd_inv (m n : ℤ) :
    (shiftFunctorAdd _ m n).inv.app A = (A.shiftAddIso m n).inv := by
  rw [ShiftMkCore.shiftFunctorAdd_eq shiftCore]
  rfl

attribute [local simp] shiftFunctor_obj shiftFunctor_map

/-! ## Cone triangles -/

/-- The sign **minus** on the last map matches Mathlib conventions. -/
@[implicit_reducible] def coneTriangle (f : A ⟶ B) : Triangle (Cell C) :=
  Triangle.mk f (inCone f) (-πCone f)

/-! ## Yoneda coherence -/

section

attribute [local simp] Cx.shiftFunctor_obj Cx.shiftFunctor_map

def yonedaComm (n : ℤ) :
    shiftFunctor _ n ⋙ yonedaFunctor C ≅ yonedaFunctor C ⋙ shiftFunctor _ n :=
  NatIso.ofComponents (fun A => A.yonedaShiftIso n)
    (fun f => yonedaShiftIso_naturality n f)

lemma yonedaComm_hom (n) : (yonedaComm n).hom.app A = (A.yonedaShiftIso n).hom := rfl

instance : (yonedaFunctor C).CommShift ℤ where
  commShiftIso := yonedaComm
  commShiftIso_zero := by
    ext X : 3
    rw [Functor.CommShift.isoZero_hom_app, shiftFunctorZero_hom, Cx.shiftFunctorZero_inv]
    dsimp [yonedaComm_hom]
    ext
    dsimp
    ext
    simp [val_yonedaMap]
    exact (comp_delta X.X _ _).symm
  commShiftIso_add m n := by
    ext X : 3
    rw [Functor.CommShift.isoAdd_hom_app, shiftFunctorAdd_hom, Cx.shiftFunctorAdd_inv]
    dsimp [yonedaComm_hom]
    ext
    dsimp
    ext
    simp [val_yonedaMap]
    exact (comp_delta X.X _ _).symm

lemma yoneda_commShift_hom (n : ℤ) :
    ((yonedaFunctor C).commShiftIso n).hom.app A = (A.yonedaShiftIso n).hom := rfl
lemma yoneda_commShift_inv (n : ℤ) :
    ((yonedaFunctor C).commShiftIso n).inv.app A = (A.yonedaShiftIso n).inv := rfl

def mapTriangleIsoMk {C' D : Type*} [Category* C'] [Category* D]
    [HasShift C' ℤ] [HasShift D ℤ] (F : C' ⥤ D) [F.CommShift ℤ]
    (T : Triangle C')
    {Z : D} (g : F.obj T.obj₂ ⟶ Z) (h : Z ⟶ (F.obj T.obj₁)⟦(1:ℤ)⟧)
    (e : F.obj T.obj₃ ≅ Z)
    (gg : F.map T.mor₂ ≫ e.hom = g)
    (hh : e.hom ≫ h = F.map T.mor₃ ≫ (F.commShiftIso (1:ℤ)).hom.app T.obj₁) :
    F.mapTriangle.obj T ≅ Triangle.mk (F.map T.mor₁) g h :=
  Triangle.isoMk _ _ (Iso.refl (F.obj T.obj₁)) (Iso.refl (F.obj T.obj₂)) e
    (by
      change F.map T.mor₁ ≫ 𝟙 _ = 𝟙 _ ≫ F.map T.mor₁
      simp)
    (gg.trans (Category.id_comp g).symm)
    (by
      change (_ ≫ _) ≫ (𝟙 _)⟦(1:ℤ)⟧' = e.hom ≫ h
      rw [hh, CategoryTheory.Functor.map_id, Category.comp_id])


def coneTriangleIsoMk {D : Type*} [Category* D] [HasShift D ℤ] [Preadditive D]
    (F : Cell C ⥤ D) [F.Additive] [F.CommShift ℤ]
    (f : A ⟶ B)
    {Z : D} (g : F.obj B ⟶ Z) (h : Z ⟶ (F.obj A)⟦(1:ℤ)⟧)
    (e : F.obj (cone f) ≅ Z)
    (gg : F.map (inCone f) ≫ e.hom = g)
    (hh : e.hom ≫ h = F.map (πCone f) ≫ (F.commShiftIso (1:ℤ)).hom.app A) :
    F.mapTriangle.obj (coneTriangle f) ≅ Triangle.mk (F.map f) g (-h) :=
  mapTriangleIsoMk F _ _ _ e gg (by
    change e.hom ≫ (-h) = F.map (-πCone f) ≫ (F.commShiftIso (1:ℤ)).hom.app A
    rw [F.map_neg, Preadditive.comp_neg, hh, Preadditive.neg_comp])

def yonedaTriangleIso (f : A ⟶ B) :
    (yonedaFunctor C).mapTriangle.obj (coneTriangle f) ≅
      Cx.coneTriangle (yonedaMap f) :=
  coneTriangleIsoMk _ _ _ _ (yonedaConeIso f)
    (yonedaConeIso_ι f) (yonedaConeIso_π f)

end

/-! ## DG functors -/

namespace DGF

variable {D : Type u'} [Category.{v'} D] (F : DGF C D)

instance : F.functor.Additive where
  map_add := F.mapHom_add ..

lemma shiftZeroIso_hom_mat :
    A.shiftZeroIso.hom.mat = A.shiftDn 0 := rfl
lemma shiftZeroIso_inv_mat :
    A.shiftZeroIso.inv.mat = A.shiftUp 0 := rfl

lemma shiftAddIso_hom_mat (m n : ℤ) :
    (A.shiftAddIso m n).hom.mat =
      A.shiftDn (m+n) ≫ₘ A.shiftUp m ≫ₘ (A.shift m).shiftUp n := by
  ext; simp [Mat.comp_f]

lemma shiftAddIso_inv_mat (m n : ℤ) :
    (A.shiftAddIso m n).inv.mat =
      (A.shift m).shiftDn n ≫ₘ A.shiftDn m ≫ₘ A.shiftUp (m+n) := by
  ext; simp [Mat.comp_f]

def comm (n : ℤ) :
    shiftFunctor _ n ⋙ F.functor ≅ F.functor ⋙ shiftFunctor _ n :=
  NatIso.ofComponents (fun A => F.shiftIso A n)
    (fun f => F.shiftIso_naturality n f)
lemma comm_hom (n) : (F.comm n).hom.app A = (F.shiftIso A n).hom := rfl

instance : F.functor.CommShift ℤ where
  commShiftIso := F.comm
  commShiftIso_zero := by
    ext X : 3
    rw [Functor.CommShift.isoZero_hom_app, shiftFunctorZero_hom, shiftFunctorZero_inv]
    dsimp [comm_hom]
    apply Hom.mat_injective
    simp [shiftIso_hom_mat, shiftZeroIso_hom_mat, shiftZeroIso_inv_mat]
  commShiftIso_add m n := by
    ext X : 3
    rw [Functor.CommShift.isoAdd_hom_app, shiftFunctorAdd_hom, shiftFunctorAdd_inv]
    dsimp [comm_hom]
    apply Hom.mat_injective
    simp [shiftMap_mat, shiftIso_hom_mat, shiftAddIso_hom_mat, shiftAddIso_inv_mat,
      Mat.assoc, F.map_assoc_of (shiftUp_shiftDn ..)]

lemma commShift_hom (n : ℤ) :
    (F.functor.commShiftIso n).hom.app A = (F.shiftIso A n).hom := rfl
lemma commShift_inv (n : ℤ) :
    (F.functor.commShiftIso n).inv.app A = (F.shiftIso A n).inv := rfl

def coneTriangleIso (f : A ⟶ B) :
    F.functor.mapTriangle.obj (coneTriangle f) ≅ coneTriangle (F.mapHom f) :=
  coneTriangleIsoMk _ _ _ _ (F.coneIso f)
    (F.inCone_coneIso f) (F.coneIso_πCone f)

end DGF

/-! ## Homotopy through Yoneda -/

/-- Unlocalized derived Yoneda (target: homotopy category). -/
abbrev cellY (C : Type u) [Category.{v} C] :=
  yonedaFunctor C ⋙ Cx.ho Cᵒᵖ

lemma cellY_triangle (f : A ⟶ B) :
    (cellY C).mapTriangle.obj (coneTriangle f) ∈ distTriang (Cx.Ho Cᵒᵖ) :=
  isomorphic_distinguished _ (Cx.ho_triangle (yonedaMap f)) _
    (((yonedaFunctor C).mapTriangleCompIso _).app _ ≪≫
      (Cx.ho Cᵒᵖ).mapTriangle.mapIso (yonedaTriangleIso f))

section
variable {P Q : Cᵒᵖ ⥤ Cx.{v}}

lemma yonedaCl_eq_iff_map (f g : A.yoneda ⟶ P) :
    yonedaCl f = yonedaCl g ↔ (Cx.ho Cᵒᵖ).map f = (Cx.ho Cᵒᵖ).map g := by
  rw [yonedaCl_eq_iff, Cx.ho_map_eq_iff]

variable (A P)

/-- The cohomology description of derived Yoneda classes in `Cx.Ho`. -/
def hoCl :
    ((cellY C).obj A ⟶ (Cx.ho Cᵒᵖ).obj P) ≃+ (A.coh P).H 0 where
  toFun f := yonedaCl ((Cx.ho _).preimage f)
  invFun x := (Cx.ho _).map ((yonedaCl_surjective x).choose)
  left_inv f :=
    ((yonedaCl_eq_iff_map ..).mp (yonedaCl_surjective _).choose_spec).trans
      ((Cx.ho _).map_preimage f)
  right_inv x :=
    ((yonedaCl_eq_iff_map ..).mpr ((Cx.ho _).map_preimage _)).trans
      (yonedaCl_surjective x).choose_spec
  map_add' f g := by rw [← map_add, yonedaCl_eq_iff_map]; simp

variable {A P}

lemma hoCl_map (f : A.yoneda ⟶ P) :
    A.hoCl P ((Cx.ho _).map f) = yonedaCl f :=
  (yonedaCl_eq_iff_map ..).mpr ((Cx.ho _).map_preimage _)

lemma hoCl_comp (g : (cellY C).obj A ⟶ (Cx.ho _).obj P) (α : P ⟶ Q) :
    A.hoCl Q (g ≫ (Cx.ho _).map α) = (A.cohTrans α).H 0 (A.hoCl P g) := by
  obtain ⟨g, rfl⟩ := (Cx.ho _).map_surjective (X := A.yoneda) g
  rw [← (Cx.ho _).map_comp, hoCl_map, hoCl_map, yonedaCl_comp]

lemma hoCl_pre (f : A ⟶ B) (g : (cellY C).obj B ⟶ (Cx.ho _).obj P) :
    A.hoCl P ((cellY C).map f ≫ g) = (pull P f).H 0 (B.hoCl P g) := by
  obtain ⟨g, rfl⟩ := (Cx.ho _).map_surjective (X := B.yoneda) g
  change A.hoCl P ((Cx.ho _).map (yonedaMap f) ≫ _) = _
  rw [← (Cx.ho _).map_comp, hoCl_map, hoCl_map, yonedaCl_pre]
end

lemma cellY_map_zero_iff (f : A ⟶ B) :
    (cellY C).map f = 0 ↔ Homotopic f 0 := by
  change (Cx.ho _).map (yonedaMap f) = 0 ↔ _
  rw [← (A.hoCl B.yoneda).injective.eq_iff, map_zero, hoCl_map (yonedaMap f),
    yonedaCl_zero_iff, homotopic_zero_iff]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨(yonedaFunctor C).preimage k, (yonedaFunctor C).map_injective
      (by rw [(yonedaFunctor C).map_comp, (yonedaFunctor C).map_preimage]; exact hk)⟩
  · rintro ⟨k, rfl⟩
    exact ⟨yonedaMap k, (yonedaMap_comp ..).symm⟩

lemma cellY_map_eq_iff (f g : A ⟶ B) :
    (cellY C).map f = (cellY C).map g ↔ Homotopic f g := by
  rw [← sub_eq_zero, ← (cellY C).map_sub, cellY_map_zero_iff,
    Homotopic.sub_zero_iff]

/-! ## The homotopy category -/

@[implicit_reducible]
def homotopyRel (C : Type u) [Category.{v} C] : HomRel (Cell C) :=
  fun _ _ => Homotopic

instance : Congruence (homotopyRel C) where
  equivalence := ⟨Homotopic.refl, Homotopic.symm, Homotopic.trans⟩
  comp_left _ := Homotopic.comp_left _
  comp_right _ := Homotopic.comp_right _

/-- Cells up to homotopy. -/
abbrev HCell (C : Type u) [Category.{v} C] :=
  CategoryTheory.Quotient (homotopyRel C)

/-- Projection from cells to cells up to homotopy. -/
abbrev hproj (C : Type u) [Category.{v} C] : Cell C ⥤ HCell C :=
  Quotient.functor (homotopyRel C)

instance : Preadditive (HCell C) :=
  Quotient.preadditive _ (fun _ _ _ _ _ _ => Homotopic.add)

instance : (hproj C).Additive :=
  Quotient.functor_additive _ _

instance : HasZeroObject (HCell C) :=
  ⟨⟨_, (hproj C).map_isZero (isZero_empty C)⟩⟩

lemma hproj_eq_iff (f g : A ⟶ B) :
    (hproj C).map f = (hproj C).map g ↔ Homotopic f g :=
  Quotient.functor_map_eq_iff _ _ _

lemma hproj_surjective (C : Type u) [Category.{v} C] :
    Function.Surjective (hproj C).obj :=
  fun X => ⟨X.as, rfl⟩

instance : (homotopyRel C).IsCompatibleWithShift ℤ where
  condition n X Z f g h := (cellY_map_eq_iff ..).mp (by
    rw [← cancel_mono (((cellY C).commShiftIso n).hom.app Z),
      (cellY C).commShiftIso_hom_naturality, (cellY C).commShiftIso_hom_naturality,
      (cellY_map_eq_iff ..).mpr h])

instance (n : ℤ) : (shiftFunctor (HCell C) n).Additive := by
  have := Functor.additive_of_iso ((hproj C).commShiftIso n)
  exact (hproj C).additive_of_full_essSurj_comp _

section

variable {D : Type u'} [Category.{v'} D] (F : Cell C ⥤ D)
  (hf : ∀ ⦃A B⦄ (f g : A ⟶ B), Homotopic f g → F.map f = F.map g)

/-- Strict lift to cells up to homotopy. -/
abbrev hlift (hf : ∀ ⦃A B⦄ (f g : A ⟶ B), Homotopic f g → F.map f = F.map g) :=
  CategoryTheory.Quotient.lift (homotopyRel C) F (@hf)

lemma hlift_obj (A) : (hlift F hf).obj ((hproj C).obj A) = F.obj A := rfl
lemma hlift_map (f : A ⟶ B) : (hlift F hf).map ((hproj C).map f) = F.map f := rfl

instance [Preadditive D] [F.Additive] : (hlift F hf).Additive := by
  have : (hproj C ⋙ hlift F hf).Additive := ‹F.Additive›
  exact (hproj C).additive_of_full_essSurj_comp _

variable [HasShift D ℤ] [F.CommShift ℤ]

def hliftTriangleIso (T : Triangle (Cell C)) :
    (hlift F hf).mapTriangle.obj ((hproj C).mapTriangle.obj T) ≅ F.mapTriangle.obj T :=
  (((hproj C).mapTriangleCompIso (hlift F hf)).symm ≪≫
    Functor.mapTriangleIso (Quotient.lift.isLift (homotopyRel C) F (@hf))).app T

end

/-- Fully faithful realization of the homotopy category of cells. -/
abbrev hcellY (C : Type u) [Category.{v} C] :=
  hlift (cellY C) (fun _ _ f g => (cellY_map_eq_iff f g).mpr)

instance : (hcellY C).Faithful where
  map_injective {X Z} := by
    obtain ⟨X,rfl⟩ := hproj_surjective C X
    obtain ⟨Z,rfl⟩ := hproj_surjective C Z
    intro f g
    obtain ⟨f,rfl⟩ := (hproj C).map_surjective f
    obtain ⟨g,rfl⟩ := (hproj C).map_surjective g
    exact fun h => (hproj_eq_iff ..).mpr ((cellY_map_eq_iff ..).mp h)

instance : (hcellY C).Full where
  map_surjective {X Z} := by
    obtain ⟨X,rfl⟩ := hproj_surjective C X
    obtain ⟨Z,rfl⟩ := hproj_surjective C Z
    intro f
    obtain ⟨f,rfl⟩ := (cellY C).map_surjective (X := X) (Y := Z) f
    exact ⟨(hproj C).map f,rfl⟩

/-! ## A transfer lemma -/

section Transfer

variable {S D : Type*} [Category* S] [HasZeroObject S] [Preadditive S]
  [HasShift S ℤ] [∀ (n : ℤ), (shiftFunctor S n).Additive]
  [Category* D] [HasZeroObject D] [Preadditive D]
  [HasShift D ℤ] [∀ (n : ℤ), (shiftFunctor D n).Additive]
  [Pretriangulated D] (F : S ⥤ D)
  [F.Additive] [F.CommShift ℤ] [F.Full] [F.Faithful]

/-- Transfer pretriangulation along a fully faithful functor.
See also `Mathlib.CategoryTheory.Triangulated.Subcategory`. -/
@[implicit_reducible] def transferPretriangulated
    (cone : ∀ {X Z : S} (f : X ⟶ Z),
      ∃ (W : S) (g : Z ⟶ W), ∃ h, F.mapTriangle.obj (Triangle.mk f g h) ∈ distTriang D) :
    Pretriangulated S where
  distinguishedTriangles := {T | F.mapTriangle.obj T ∈ distTriang D}
  distinguished_cocone_triangle := cone
  isomorphic_distinguished _ p _ e :=
    (distinguished_iff_of_iso (F.mapTriangle.mapIso e)).mpr p
  contractible_distinguished X :=
    (Triangle.distinguished_iff_of_isZero₃ _
      (F.map_isZero (isZero_zero S))).mpr (inferInstanceAs (IsIso (F.map (𝟙 X))))
  rotate_distinguished_triangle T := calc
    _ ↔ (F.mapTriangle.obj T).rotate ∈ distTriang D := rotate_distinguished_triangle _
    _ ↔ _ := distinguished_iff_of_iso (F.mapTriangleRotateIso.app T)
  complete_distinguished_triangle_morphism T U p q a b h := by
    obtain ⟨c, hc₁, hc₂⟩ := complete_distinguished_triangle_morphism
      (F.mapTriangle.obj T) (F.mapTriangle.obj U) p q (F.map a) (F.map b)
        (show F.map T.mor₁ ≫ _ = _ ≫ F.map U.mor₁ by rw [← F.map_comp, h, F.map_comp])
    change F.obj T.obj₃ ⟶ F.obj U.obj₃ at c
    change F.map T.mor₂ ≫ _ = _ ≫ F.map U.mor₂ at hc₁
    change (F.map T.mor₃ ≫ (F.commShiftIso (1:ℤ)).hom.app T.obj₁) ≫ (F.map a)⟦(1:ℤ)⟧' =
      c ≫ F.map U.mor₃ ≫ (F.commShiftIso (1:ℤ)).hom.app U.obj₁ at hc₂
    obtain ⟨c, rfl⟩ := F.map_surjective c
    rw [Category.assoc, ← F.commShiftIso_hom_naturality, ← Category.assoc,
      ← Category.assoc (F.map c)] at hc₂
    exact ⟨c,
      F.map_injective (by rw [F.map_comp, F.map_comp]; exact hc₁),
      F.map_injective (by rw [F.map_comp, F.map_comp]; exact (cancel_mono _).mp hc₂)⟩

end Transfer

/-! ## Triangulation -/

lemma hcellY_triangle (f : A ⟶ B) :
    (hcellY C).mapTriangle.obj ((hproj C).mapTriangle.obj (coneTriangle f)) ∈
      distTriang (Cx.Ho Cᵒᵖ) :=
  isomorphic_distinguished _ (cellY_triangle f) _
    (hliftTriangleIso (cellY C) _ _)

instance : Pretriangulated (HCell C) :=
  transferPretriangulated (hcellY C) (by
    intro X Z f
    obtain ⟨X,rfl⟩ := hproj_surjective C X
    obtain ⟨Z,rfl⟩ := hproj_surjective C Z
    obtain ⟨f,rfl⟩ := (hproj C).map_surjective f
    exact ⟨_, _, _, hcellY_triangle f⟩)

instance : (hcellY C).IsTriangulated where
  map_distinguished _ h := h

instance : IsTriangulated (HCell C) :=
  IsTriangulated.of_fully_faithful_triangulated_functor (hcellY C)

lemma hproj_triangle (f : A ⟶ B) :
    (hproj C).mapTriangle.obj (coneTriangle f) ∈ distTriang (HCell C) :=
  hcellY_triangle f

lemma hproj_triangle_iff (T : Triangle (HCell C)) :
    T ∈ distTriang (HCell C) ↔
      ∃ (X Z : Cell C) (f : X ⟶ Z),
        Nonempty (T ≅ (hproj C).mapTriangle.obj (coneTriangle f)) := by
  constructor
  · intro h
    obtain ⟨f,hf⟩ := (hproj C).map_surjective (X := T.obj₁.as) (Y := T.obj₂.as) T.mor₁
    exact ⟨_, _, f, ⟨isoTriangleOfIso₁₂ _ _ h (hproj_triangle f)
      (Iso.refl _) (Iso.refl _) (by
        change T.mor₁ ≫ 𝟙 _ = 𝟙 _ ≫ (hproj C).map f
        rw [Category.comp_id, Category.id_comp]
        exact hf.symm)⟩⟩
  · rintro ⟨_,_,f,⟨e⟩⟩
    exact isomorphic_distinguished _ (hproj_triangle f) _ e

/-! ## Cylinder and exactness -/

open Preadditive

lemma map_eq_of_homotopic_aux {D : Type*} [Category* D] (F : Cell C ⥤ D)
    {f g : A ⟶ B} (h : Homotopic f g)
    (inv : IsIso (F.map (-πCone (0 : A.shift (-1) ⟶ cone (𝟙 A))))) :
    F.map f = F.map g := by
  obtain ⟨k,hk⟩ := (homotopic_zero_iff (f-g)).mp (Homotopic.sub_zero_iff.mpr h)
  let e : A ≅ (A.shift (-1)).shift 1 :=
    (shiftNegShift A (1:ℤ)).symm
  let d : A.shift (-1) ⟶ cone (𝟙 A) := 0
  let s := coneLift d e.hom (by simp [d])
  let t := s + inCone (𝟙 A) ≫ inCone d
  let v := coneDesc d k (by simp [d])
  let w := πCone d ≫ e.inv ≫ g + v
  have hsv : s ≫ v = 0 := by ext; simp [s,v,comp_f,Fintype.sum_sum_type]
  have hs : s ≫ w = g := by rw [comp_add, hsv]; simp [s]
  have ht : t ≫ w = f := by
    rw [add_comp, hs, Category.assoc]
    simp [w,v,hk]
  have : F.map t = F.map s := by
    change IsIso (F.map (-πCone d)) at inv
    rw [← cancel_mono (F.map (-πCone d)), ← F.map_comp, ← F.map_comp]
    simp [t]
  rw [← ht, ← hs, F.map_comp, F.map_comp, this]

variable {D : Type u'} [Category.{v'} D] [HasZeroObject D] [Preadditive D]
  [HasShift D ℤ] [∀ (n : ℤ), (shiftFunctor D n).Additive]
  [Pretriangulated D] (F : Cell C ⥤ D) [F.CommShift ℤ]

/-- Condition that a functor out of cells sends cone triangles to
distinguished triangles. This implies factoring up to homotopy,
and additivity. -/
def ExactCell : Prop :=
  ∀ ⦃A B : Cell C⦄ (f : A ⟶ B),
    F.mapTriangle.obj (coneTriangle f) ∈ distTriang D

namespace ExactCell

variable {F}

lemma cone_iso (p : ExactCell F) (f : A ⟶ B) :
    IsZero (F.obj (cone f)) ↔ IsIso (F.map f) :=
  Triangle.isZero₃_iff_isIso₁ _ (p f)

lemma π_iso (p : ExactCell F) (f : A ⟶ B) :
    IsZero (F.obj B) ↔ IsIso (F.map (-πCone f)) := by
  refine (Triangle.isZero₂_iff_isIso₃ _ (p f)).trans ?_
  change IsIso (F.map (-πCone f) ≫ (F.commShiftIso (1:ℤ)).hom.app A) ↔ _
  exact isIso_comp_right_iff (F.map (X := _) (Y := A⟦(1:ℤ)⟧) (-πCone f))
    ((F.commShiftIso (1:ℤ)).hom.app A)

lemma homotopic (p : ExactCell F) (f g : A ⟶ B) (h : Homotopic f g) :
    F.map f = F.map g :=
  map_eq_of_homotopic_aux F h ((p.π_iso _).mp ((p.cone_iso _).mpr (by infer_instance)))

lemma hlift_triangulated (p : ExactCell F) (hf) :
    (hlift F hf).IsTriangulated where
  map_distinguished T hT := by
    obtain ⟨_, _, f, ⟨e⟩⟩ := (hproj_triangle_iff T).mp hT
    exact isomorphic_distinguished _ (p f) _
      ((hlift F hf).mapTriangle.mapIso e ≪≫ hliftTriangleIso F hf _)

lemma additive (p : ExactCell F) : F.Additive := by
  have := p.hlift_triangulated (fun _ _ => p.homotopic)
  exact inferInstanceAs (hproj C ⋙ hlift F (fun _ _ => p.homotopic)).Additive

variable {C' : Type*} [Category* C'] {E : Type*} [Category* E]
  [HasZeroObject E] [Preadditive E] [HasShift E ℤ]
  [∀ (n : ℤ), (shiftFunctor E n).Additive] [Pretriangulated E]

lemma comp (p : ExactCell F) (G : D ⥤ E) [G.CommShift ℤ] [G.IsTriangulated] :
    ExactCell (F ⋙ G) :=
  fun _ _ f => isomorphic_distinguished _ (G.map_distinguished _ (p f)) _
    ((F.mapTriangleCompIso G).app _)

lemma dg (p : ExactCell F) (G : DGF C' C) :
    ExactCell (G.functor ⋙ F) :=
  fun _ _ f => isomorphic_distinguished _ (p (G.mapHom f)) _
    (((G.functor.mapTriangleCompIso F).app _) ≪≫ F.mapTriangle.mapIso (G.coneTriangleIso f))

lemma of_iso (p : ExactCell F) {G : Cell C ⥤ D} [G.CommShift ℤ]
    (e : F ≅ G) [NatTrans.CommShift e.hom ℤ] : ExactCell G :=
  fun _ _ f => isomorphic_distinguished _ (p f) _
    (((Functor.mapTriangleIso e).app _).symm)

end ExactCell

lemma exactCell_hproj : ExactCell (hproj C) := fun _ _ f => hproj_triangle f
lemma exactCell_cellY : ExactCell (cellY C) := fun _ _ f => cellY_triangle f

namespace DGF

variable {C' : Type*} [Category* C'] (G : DGF C C')

/-- A DG functor induces a triangulated functor of homotopy categories. -/
abbrev hfunctor : HCell C ⥤ HCell C' :=
  hlift (G.functor ⋙ hproj C') (fun _ _ _ _ h =>
    (hproj_eq_iff ..).mpr (G.homotopic h))

instance : G.hfunctor.IsTriangulated :=
  (exactCell_hproj.dg G).hlift_triangulated _

lemma hfunctor_obj (A) :
    G.hfunctor.obj ((hproj C).obj A) = (hproj C').obj (G.obj A) := rfl

lemma hfunctor_map (f : A ⟶ B) :
    G.hfunctor.map ((hproj C).map f) = (hproj C').map (G.mapHom f) := rfl

end DGF

end OAI.NumberTheory.Transcendence.Cell
