module

public import OAI.NumberTheory.Transcendence.MixedTate.Tri.Thick
public import Mathlib.CategoryTheory.Localization.Predicate
public import Mathlib.CategoryTheory.Linear.LinearFunctor
import OAI.NumberTheory.Transcendence.MixedTate.DA.Triangulated

/-!
# A rational Verdier presentation

We reuse the method and code from
`OAI.NumberTheory.Transcendence.MixedTate.DA.{Defs,Localization,Triangulated}`
to set up a flexible presentation of rational motives.
From a category and a class `k` of relations (cells),
we automatically add rationalization, then take the Verdier
quotient of cells, i.e. a triangulated category BEFORE passing to
the idempotent completion.

* `V.Test k` relations (including rationalization);
  `V.Null k` thick closure; `V.W k` weak equivalences.
* `V k` category; `Q k` projection from cells.
* `V.roof`, `V.Q_map_eq_iff`, `V.triangle_distinguished`,
  `V.triangle_iff`, `V.lift`, `V.lift_triangulated`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.LocalMotives

open CategoryTheory Limits Cell

variable {C₀ : Type*} [Category* C₀] {k : Cell C₀ → Prop}

namespace V

inductive Test (k : Cell C₀ → Prop) : Cell C₀ → Prop
  | of {A} (h : k A) : Test k A
  | rat (A) (n : ℕ) (hn : n ≠ 0) : Test k (cone (n • 𝟙 A))

abbrev Null (k : Cell C₀ → Prop) := Thick (Test k)
abbrev W (k : Cell C₀ → Prop) := Cell.weak (Test k)

end V

structure V (k : Cell C₀ → Prop) where
  cell : Cell C₀

namespace V

structure Hom (M N : V k) where
  val : (W k).Q.obj M.cell ⟶ (W k).Q.obj N.cell

lemma Hom.inj {M N : V k} {f g : Hom M N} (h : f.val = g.val) : f = g :=
  congrArg Hom.mk h

instance : Category (V k) where
  Hom := Hom
  id _ := ⟨𝟙 _⟩
  comp f g := ⟨f.val ≫ g.val⟩
  id_comp _ := Hom.inj (Category.id_comp _)
  comp_id _ := Hom.inj (Category.comp_id _)
  assoc _ _ _ := Hom.inj (Category.assoc ..)

/-- Localization functor from cells to motives. -/
@[implicit_reducible] def Q (k : Cell C₀ → Prop) : Cell C₀ ⥤ V k where
  obj A := ⟨A⟩
  map f := ⟨(W k).Q.map f⟩
  map_id _ := Hom.inj ((W k).Q.map_id _)
  map_comp _ _ := Hom.inj ((W k).Q.map_comp ..)

@[simp] lemma cell_Q_obj (A) : ((Q k).obj A).cell = A := rfl

lemma Q_obj_cell (M : V k) : (Q k).obj M.cell = M := rfl

lemma Q_obj_surjective (k : Cell C₀ → Prop) : Function.Surjective (Q k).obj :=
  fun M => ⟨M.cell,rfl⟩

section

variable {A B : Cell C₀}

def qIso {f : A ⟶ B} (h : W k f) : (Q k).obj A ≅ (Q k).obj B where
  hom := (Q k).map f
  inv := ⟨Localization.Construction.wInv f h⟩
  hom_inv_id := Hom.inj (Localization.Construction.wIso f h).hom_inv_id
  inv_hom_id := Hom.inj (Localization.Construction.wIso f h).inv_hom_id

@[simp] lemma qIso_hom {f : A ⟶ B} (h : W k f) : (qIso h).hom = (Q k).map f := rfl

@[reassoc (attr := simp)] lemma qIso_hom_inv {f : A ⟶ B} (h : W k f) :
    (Q k).map f ≫ (qIso h).inv = 𝟙 _ := (qIso h).hom_inv_id

@[reassoc (attr := simp)] lemma qIso_inv_hom {f : A ⟶ B} (h : W k f) :
    (qIso h).inv ≫ (Q k).map f = 𝟙 _ := (qIso h).inv_hom_id

lemma isIso_Q_map {f : A ⟶ B} (h : W k f) : IsIso ((Q k).map f) :=
  (qIso h).isIso_hom

lemma Q_inverts (k : Cell C₀ → Prop) : (W k).IsInvertedBy (Q k) :=
  fun _ _ _ => isIso_Q_map

private def fromLoc : (W k).Localization ⥤ V k where
  obj X := ⟨(Localization.Construction.objEquiv (W k)).symm X⟩
  map f := ⟨f⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Path induction for morphisms in motives. -/
@[elab_as_elim] lemma map_induction
    {P : ∀ {X Y : V k}, (X ⟶ Y) → Prop} {X Y : V k} (f : X ⟶ Y)
    (map : ∀ {A B} (g : A ⟶ B), P ((Q k).map g))
    (inv : ∀ {A B} (g : A ⟶ B) (h : W k g), P (qIso h).inv)
    (comp : ∀ {X Y Z} (f : X ⟶ Y) (g : Y ⟶ Z), P f → P g → P (f ≫ g)) :
    P f := by
  let P' : MorphismProperty (W k).Localization := fun _ _ g => P (fromLoc.map g)
  have : P'.IsStableUnderComposition := ⟨fun f g => comp (fromLoc.map f) (fromLoc.map g)⟩
  change P' f.val
  rw [Localization.Construction.morphismProperty_eq_top P' (@map) (@inv)]
  trivial

variable {D : Type*} [Category* D]

section

variable (F : Cell C₀ ⥤ D) (h : (W k).IsInvertedBy F)

@[implicit_reducible] def lift (h : (W k).IsInvertedBy F) : V k ⥤ D where
  obj X := F.obj X.cell
  map f := (Localization.Construction.lift F h).map f.val
  map_id _ := (Localization.Construction.lift F h).map_id _
  map_comp f g := (Localization.Construction.lift F h).map_comp f.val g.val

@[simp] lemma lift_obj (X) : (lift F h).obj X = F.obj X.cell := rfl

@[simp] lemma lift_fac : Q k ⋙ lift F h = F :=
  Localization.Construction.fac F h

@[simp] lemma lift_map (f : A ⟶ B) : (lift F h).map ((Q k).map f) = F.map f := by
  have : (lift F h).map ((Q k).map f) = 𝟙 (F.obj A) ≫ F.map f ≫ 𝟙 _ :=
    Functor.congr_hom (lift_fac F h) f
  simpa using this

end

lemma uniq (G H : V k ⥤ D) (w : Q k ⋙ G = Q k ⋙ H) : G = H := by
  have : fromLoc ⋙ G = fromLoc ⋙ H :=
    Localization.Construction.uniq _ _ w
  exact CategoryTheory.Functor.ext (F := G) (G := H)
    (fun X => Functor.congr_obj this ((W k).Q.obj X.cell))
    (fun _ _ f => Functor.congr_hom this f.val)

def strictLocalization :
    Localization.StrictUniversalPropertyFixedTarget (Q k) (W k) D :=
  ⟨Q_inverts _, lift, lift_fac, uniq⟩

instance : (Q k).IsLocalization (W k) :=
  Functor.IsLocalization.mk' _ _ strictLocalization strictLocalization

lemma naturality (G H : V k ⥤ D) (a : ∀ X, G.obj X ⟶ H.obj X)
    (h : ∀ ⦃A B⦄ (g : A ⟶ B), G.map ((Q k).map g) ≫ a _ = a _ ≫ H.map ((Q k).map g))
    {X Y} (f : X ⟶ Y) :
    G.map f ≫ a Y = a X ≫ H.map f := by
  induction f using map_induction with
  | map g => exact h g
  | inv g w =>
    have := isIso_Q_map w
    rw [← cancel_mono (H.map ((Q k).map g)), Category.assoc, Category.assoc, ← h,
      ← Category.assoc, ← G.map_comp, ← H.map_comp, qIso_inv_hom]
    simp
  | comp f g ih ih' =>
    rw [G.map_comp, Category.assoc, ih', ← Category.assoc, ih, Category.assoc, ← H.map_comp]

open Opposite

section
variable (F : (Cell C₀)ᵒᵖ ⥤ D)
  (h : ∀ ⦃A B⦄ (f : A ⟶ B), W k f → IsIso (F.map f.op))

include h in
lemma liftOp_aux : (W k).IsInvertedBy F.rightOp := by
  intro A B f w
  have := h f w
  change IsIso (F.map f.op).op
  infer_instance

@[implicit_reducible] def liftOp
    (h : ∀ ⦃A B⦄ (f : A ⟶ B), W k f → IsIso (F.map f.op)) : (V k)ᵒᵖ ⥤ D where
  obj X := F.obj (op X.unop.cell)
  map f := ((lift F.rightOp (liftOp_aux F h)).map f.unop).unop
  map_id _ := congrArg Quiver.Hom.unop (CategoryTheory.Functor.map_id _ _)
  map_comp _ _ := congrArg Quiver.Hom.unop (CategoryTheory.Functor.map_comp _ _ _)

@[simp] lemma liftOp_obj (X) : (liftOp F h).obj (op X) = F.obj (op X.cell) := rfl

@[simp] lemma liftOp_map (f : A ⟶ B) :
    (liftOp F h).map ((Q k).map f).op = F.map f.op :=
  congrArg Quiver.Hom.unop (lift_map F.rightOp (liftOp_aux F h) f)

end

lemma naturalityOp (G H : (V k)ᵒᵖ ⥤ D) (a : ∀ X, G.obj (op X) ⟶ H.obj (op X))
    (h : ∀ ⦃A B⦄ (g : A ⟶ B),
      G.map ((Q k).map g).op ≫ a _ = a _ ≫ H.map ((Q k).map g).op)
    {X Y} (f : X ⟶ Y) :
    G.map f.op ≫ a X = a Y ≫ H.map f.op :=
  congrArg Quiver.Hom.unop (naturality H.rightOp G.rightOp (fun X => (a X).op)
    (fun _ _ g => congrArg Quiver.Hom.op (h g).symm) f).symm

lemma W_nsmul_id (A : Cell C₀) (n : ℕ) (hn : n ≠ 0) : W k (n • 𝟙 A) :=
  Thick.of (.rat A n hn)

end

open Cell Pretriangulated

variable {A B : Cell C₀} {X Y : V k}

/-! ## Addition, rational module -/

instance : Preadditive (V k) := WeakLoc.preadditive (Test k) (Q k)
instance : (Q k).Additive := WeakLoc.additive (Test k) (Q k)

instance : HasZeroObject (V k) := (Q k).hasZeroObject_of_additive

lemma isIso_nsmul (X : V k) (n : ℕ) (hn : n ≠ 0) : IsIso (n • 𝟙 X) := by
  obtain ⟨A,rfl⟩ := Q_obj_surjective k X
  rw [← (Q k).map_id, ← (Q k).map_nsmul]
  exact isIso_Q_map (W_nsmul_id A n hn)

@[no_expose] instance : Linear ℚ (V k) := RatLin.linear isIso_nsmul

lemma additive_iff {D : Type*} [Category* D] [Preadditive D] (F : V k ⥤ D) :
    F.Additive ↔ (Q k ⋙ F).Additive :=
  WeakLoc.additive_iff (Test k) (Q k) F

lemma iso_Q_iff (f : A ⟶ B) : IsIso ((Q k).map f) ↔ W k f :=
  weakLoc_iso_iff (Test k) (Q k) f

lemma isZero_Q_iff : IsZero ((Q k).obj A) ↔ Null k A :=
  weakLoc_zero_iff (Test k) (Q k)

lemma isZero_iff : IsZero X ↔ Null k X.cell :=
  isZero_Q_iff (A := X.cell)

/-! ## Roof calculus -/

lemma roof (f : (Q k).obj A ⟶ (Q k).obj B) :
    ∃ (C : Cell C₀) (s : C ⟶ A) (g : C ⟶ B),
      W k s ∧ (Q k).map s ≫ f = (Q k).map g :=
  weakLoc_roof (Test k) (Q k) f

lemma coroof (f : (Q k).obj A ⟶ (Q k).obj B) :
    ∃ (C : Cell C₀) (g : A ⟶ C) (s : B ⟶ C),
      W k s ∧ f ≫ (Q k).map s = (Q k).map g :=
  weakLoc_coroof (Test k) (Q k) f

lemma Q_map_eq_iff (f g : A ⟶ B) :
    (Q k).map f = (Q k).map g ↔
      ∃ (C : Cell C₀) (s : C ⟶ A), W k s ∧ Homotopic (s ≫ f) (s ≫ g) :=
  weakLoc_map_eq_iff (Test k) (Q k) f g

lemma Q_map_eq_iff_post (f g : A ⟶ B) :
    (Q k).map f = (Q k).map g ↔
      ∃ (C : Cell C₀) (s : B ⟶ C), W k s ∧ Homotopic (f ≫ s) (g ≫ s) :=
  weakLoc_map_eq_iff_post (Test k) (Q k) f g

lemma Q_map_eq_of_homotopic {f g : A ⟶ B} :
    Homotopic f g → (Q k).map f = (Q k).map g :=
  weakLoc_homotopic (Test k) (Q k) f g

attribute [local simp] Cell.functor_comp_obj

variable {D : Type*} [Category* D]

section

variable (F : Cell C₀ ⥤ D) (p : (W k).IsInvertedBy F)

def liftIso : Q k ⋙ lift F p ≅ F :=
  NatIso.ofComponents (fun A => Iso.refl (F.obj A)) (fun f => by simp)

lemma liftIso_hom :
    (liftIso F p).hom.app A = 𝟙 (F.obj A) := rfl

lemma liftIso_inv :
    (liftIso F p).inv.app A = 𝟙 (F.obj A) := rfl

instance [Preadditive D] [F.Additive] : (lift F p).Additive :=
  (additive_iff _).mpr (Functor.additive_of_iso (liftIso F p).symm)

end

/-! ## Shifts -/

namespace Shifting

variable (n : ℤ)

lemma proof : (W k).IsInvertedBy (shiftFunctor _ n ⋙ Q k) :=
  fun _ _ _ h => isIso_Q_map ((W k).shift h _)

@[implicit_reducible] def functor : V k ⥤ V k :=
  lift _ (proof n)

def iso : Q k ⋙ functor n ≅ shiftFunctor _ n ⋙ Q k :=
  liftIso _ (proof n)

local instance : ((Functor.whiskeringLeft _ _ (V k)).obj (Q k)).Full :=
  Localization.full_whiskeringLeft (Q k) (W k) _

local instance : ((Functor.whiskeringLeft _ _ (V k)).obj (Q k)).Faithful :=
  Localization.faithful_whiskeringLeft (Q k) (W k) _

instance : HasShift (V k) ℤ := HasShift.induced (Q k) ℤ functor iso
instance : (Q k).CommShift ℤ :=
  Functor.CommShift.ofInduced (Q k) ℤ functor iso

lemma iso_hom : (iso n).hom.app A = 𝟙 ((Q k).obj (A.shift n)) := rfl
lemma iso_inv : (iso n).inv.app A = 𝟙 ((Q k).obj (A.shift n)) := rfl

lemma zero_hom :
    (shiftFunctorZero _ ℤ).hom.app ((Q k).obj A) =
      (Q k).map A.shiftZeroIso.hom := by
  refine (shiftFunctorZero_hom_app_obj_of_induced (Q k) ℤ functor iso A).trans ?_
  rw [iso_hom, Cell.shiftFunctorZero_hom]
  exact Category.id_comp _

lemma zero_inv :
    (shiftFunctorZero _ ℤ).inv.app ((Q k).obj A) =
      (Q k).map A.shiftZeroIso.inv := by
  refine (shiftFunctorZero_inv_app_obj_of_induced (Q k) ℤ functor iso A).trans ?_
  rw [iso_inv, Cell.shiftFunctorZero_inv]
  exact Category.comp_id _

lemma functor_obj :
    (functor n).obj X = (Q k).obj (X.cell.shift n) := rfl

lemma add_hom (a b : ℤ) :
    (shiftFunctorAdd _ a b).hom.app ((Q k).obj A) =
      (Q k).map (A.shiftAddIso a b).hom := by
  refine (shiftFunctorAdd_hom_app_obj_of_induced (Q k) functor iso a b A).trans ?_
  rw [iso_hom, iso_inv, iso_inv, Cell.shiftFunctorAdd_hom]
  dsimp [functor_obj, Cell.shiftFunctor_obj]
  rw [(functor b).map_id]
  simp [functor_obj]

lemma add_inv (a b : ℤ) :
    (shiftFunctorAdd _ a b).inv.app ((Q k).obj A) =
      (Q k).map (A.shiftAddIso a b).inv := by
  refine (shiftFunctorAdd_inv_app_obj_of_induced (Q k) functor iso a b A).trans ?_
  rw [iso_hom, iso_hom, iso_inv, Cell.shiftFunctorAdd_inv]
  dsimp [functor_obj, Cell.shiftFunctor_obj]
  rw [(functor b).map_id]
  simp [functor_obj]

end Shifting

instance (n : ℤ) : (shiftFunctor (V k) n).Additive :=
  WeakLoc.shift_additive (Test k) (Q k) n

@[simp] lemma cell_shift (n : ℤ) : (X⟦n⟧).cell = X.cell.shift n := rfl

lemma shift_obj (n : ℤ) : X⟦n⟧ = (Q k).obj (X.cell.shift n) := rfl

lemma shift_Q_obj (n : ℤ) : ((Q k).obj A)⟦n⟧ = (Q k).obj (A.shift n) := rfl

lemma shift_Q_map (f : A ⟶ B) (n : ℤ) :
    ((Q k).map f)⟦n⟧' = (Q k).map (Cell.shiftMap f n) :=
  lift_map _ (Shifting.proof n) f

lemma Q_commShift_hom (n : ℤ) :
    ((Q k).commShiftIso n).hom.app A = 𝟙 ((Q k).obj (A.shift n)) := rfl

lemma Q_commShift_inv (n : ℤ) :
    ((Q k).commShiftIso n).inv.app A = 𝟙 ((Q k).obj (A.shift n)) := rfl

lemma shiftZero_hom :
    (shiftFunctorZero _ ℤ).hom.app X = (Q k).map X.cell.shiftZeroIso.hom :=
  Shifting.zero_hom (A := X.cell)

lemma shiftZero_inv :
    (shiftFunctorZero _ ℤ).inv.app X = (Q k).map X.cell.shiftZeroIso.inv :=
  Shifting.zero_inv (A := X.cell)

lemma shiftAdd_hom (m n : ℤ) :
    (shiftFunctorAdd _ m n).hom.app X = (Q k).map (X.cell.shiftAddIso m n).hom :=
  Shifting.add_hom (A := X.cell) ..

lemma shiftAdd_inv (m n : ℤ) :
    (shiftFunctorAdd _ m n).inv.app X = (Q k).map (X.cell.shiftAddIso m n).inv :=
  Shifting.add_inv (A := X.cell) ..

/-! ## Triangulated category -/

instance : Pretriangulated (V k) :=
  WeakLoc.pretriangulated (Test k) (Q k)

lemma exactCell_Q : ExactCell (Q k) :=
  WeakLoc.exactCell (Test k) (Q k)

instance : IsTriangulated (V k) :=
  WeakLoc.isTriangulated (Test k) (Q k) exactCell_Q

/-- A cone triangle in motives.
Third map is **minus** the cell projection (following Mathlib's
sign convention). -/
@[implicit_reducible] def triangle (k : Cell C₀ → Prop) (f : A ⟶ B) : Triangle (V k) :=
  Triangle.mk ((Q k).map f) ((Q k).map (inCone f)) (- (Q k).map (πCone f))

@[simp] lemma triangle_obj₁ (f : A ⟶ B) : (triangle k f).obj₁ = (Q k).obj A := rfl
@[simp] lemma triangle_obj₂ (f : A ⟶ B) : (triangle k f).obj₂ = (Q k).obj B := rfl
@[simp] lemma triangle_obj₃ (f : A ⟶ B) : (triangle k f).obj₃ = (Q k).obj (cone f) := rfl
@[simp] lemma triangle_mor₁ (f : A ⟶ B) : (triangle k f).mor₁ = (Q k).map f := rfl
@[simp] lemma triangle_mor₂ (f : A ⟶ B) : (triangle k f).mor₂ = (Q k).map (inCone f) := rfl
@[simp] lemma triangle_mor₃ (f : A ⟶ B) : (triangle k f).mor₃ = -(Q k).map (πCone f) := rfl

lemma Q_triangle (f : A ⟶ B) : (Q k).mapTriangle.obj (coneTriangle f) = triangle k f :=
  congrArg (Triangle.mk _ _)
    (show (Q k).map (-πCone f) ≫ 𝟙 _ = -(Q k).map (πCone f) by simp)

lemma triangle_distinguished (f : A ⟶ B) : triangle k f ∈ distTriang (V k) := by
  rw [← Q_triangle]
  exact exactCell_Q f

lemma triangle_iff (R : Triangle (V k)) :
    R ∈ distTriang (V k) ↔
      ∃ (A B : Cell C₀) (f : A ⟶ B), Nonempty (R ≅ triangle k f) := by
  simpa only [Q_triangle] using WeakLoc.triangle_iff (Test k) (Q k) exactCell_Q R

/-! ## Descent of exact functors

Lift any exact realization on cells which vanishes on `(Test k)`. -/

lemma inverts_of_exact
    [HasZeroObject D] [Preadditive D] [HasShift D ℤ]
    [∀ (n : ℤ), (shiftFunctor D n).Additive] [Pretriangulated D]
    {F : Cell C₀ ⥤ D} [F.CommShift ℤ]
    (h : ExactCell F) (t : ∀ X, (Test k) X → IsZero (F.obj X)) :
    (W k).IsInvertedBy F :=
  h.inverts_weak t

variable [HasShift D ℤ]

section

variable {F : Cell C₀ ⥤ D} [F.CommShift ℤ]
  {R : V k ⥤ D} (e : Q k ⋙ R ≅ F)

/-- Shift compatibility for a descended functor. -/
@[implicit_reducible] def descCommShift : R.CommShift ℤ :=
  letI : Localization.Lifting (Q k) (W k) F R := ⟨e⟩
  Functor.commShiftOfLocalization (Q k) (W k) ℤ F R

lemma descCommShift_compat :
    letI := descCommShift e
    NatTrans.CommShift e.hom ℤ :=
  letI : Localization.Lifting (Q k) (W k) F R := ⟨e⟩
  NatTrans.commShift_iso_hom_of_localization (Q k) (W k) ℤ F R

lemma descCommShift_hom (n : ℤ) :
    letI := descCommShift e
    (R.commShiftIso n).hom.app ((Q k).obj A) =
      e.hom.app (A.shift n) ≫ (F.commShiftIso n).hom.app A ≫ (e.inv.app A)⟦n⟧' := by
  let := descCommShift e
  let : Localization.Lifting (Q k) (W k) F R := ⟨e⟩
  refine (Functor.commShiftOfLocalization_iso_hom_app (Q k) (W k) F R n A).trans ?_
  rw [Q_commShift_inv]
  dsimp [shift_Q_obj, Cell.shiftFunctor_obj]
  simp
  rfl

lemma descCommShift_inv (n : ℤ) :
    let := descCommShift e
    (R.commShiftIso n).inv.app ((Q k).obj A) =
      (e.hom.app A)⟦n⟧' ≫ (F.commShiftIso n).inv.app A ≫ e.inv.app (A.shift n) := by
  let := descCommShift e
  let : Localization.Lifting (Q k) (W k) F R := ⟨e⟩
  refine (Functor.commShiftOfLocalization_iso_inv_app (Q k) (W k) F R n A).trans ?_
  rw [Q_commShift_hom]
  dsimp [shift_Q_obj, Cell.shiftFunctor_obj]
  simp
  rfl

end

section

variable (F : Cell C₀ ⥤ D) [F.CommShift ℤ] (p : (W k).IsInvertedBy F)

instance : (lift F p).CommShift ℤ :=
  descCommShift (liftIso F p)

instance : NatTrans.CommShift (liftIso F p).hom ℤ :=
  descCommShift_compat _

lemma lift_commShift_hom (n : ℤ) :
    ((lift F p).commShiftIso n).hom.app X =
      (F.commShiftIso n).hom.app X.cell := by
  refine (descCommShift_hom (liftIso F p) (A := X.cell) n).trans ?_
  simp [liftIso_hom, liftIso_inv]

lemma lift_commShift_inv (n : ℤ) :
    ((lift F p).commShiftIso n).inv.app X =
      (F.commShiftIso n).inv.app X.cell := by
  refine (descCommShift_inv (liftIso F p) (A := X.cell) n).trans ?_
  simp [liftIso_hom, liftIso_inv, Cell.shiftFunctor_obj]

end

variable [HasZeroObject D] [Preadditive D]
    [∀ (n : ℤ), (shiftFunctor D n).Additive] [Pretriangulated D]

lemma triangulated_iff (R : V k ⥤ D) [R.CommShift ℤ] :
    R.IsTriangulated ↔ ExactCell (Q k ⋙ R) :=
  WeakLoc.triangulated_iff (Test k) _ exactCell_Q R

variable {R : V k ⥤ D} {F : Cell C₀ ⥤ D} [F.CommShift ℤ]

lemma triangulated_of_iso [R.CommShift ℤ]
    (e : Q k ⋙ R ≅ F) [NatTrans.CommShift e.hom ℤ] (h : ExactCell F) :
    R.IsTriangulated :=
  (triangulated_iff _).mpr (h.of_iso e.symm)

lemma descCommShift_triangulated (e : Q k ⋙ R ≅ F) (h : ExactCell F) :
    letI := descCommShift e
    R.IsTriangulated :=
  letI := descCommShift e
  have := descCommShift_compat e
  triangulated_of_iso e h

lemma lift_triangulated (h : ExactCell F) (p : (W k).IsInvertedBy F) :
    (lift F p).IsTriangulated :=
  triangulated_of_iso (liftIso F p) h

lemma null_of (x : k A) : Null k A := Thick.of (.of x)
lemma isZero_of (x : k A) : IsZero ((Q k).obj A) := isZero_Q_iff.mpr (null_of x)

-- as OAI.NumberTheory.Transcendence.MixedTate.Transfers.Verdier.Graph
lemma ratIso {E : Type*} [Category* E] [Preadditive E] [Linear ℚ E]
    {n : ℕ} (hn : n ≠ 0) (X : E) : IsIso (n • 𝟙 X) := by
  have : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [← Nat.cast_smul_eq_nsmul ℚ]
  exact ⟨(n:ℚ)⁻¹ • 𝟙 X,
    by rw [Linear.smul_comp, Category.id_comp, smul_smul, mul_inv_cancel₀ this, one_smul],
    by rw [Linear.smul_comp, Category.id_comp, smul_smul, inv_mul_cancel₀ this, one_smul]⟩

variable [Linear ℚ D]

lemma tests_of (h : ExactCell F) (t : ∀ X, k X → IsZero (F.obj X)) :
    ∀ X, Test k X → IsZero (F.obj X)
  | _, .of x => t _ x
  | _, .rat A n hn => by
    have := h.additive
    rw [h.cone_iso, F.map_nsmul, F.map_id]
    exact ratIso hn _

lemma inverts (h : ExactCell F) (t : ∀ X, k X → IsZero (F.obj X)) :
    (W k).IsInvertedBy F :=
  inverts_of_exact h (tests_of h t)

/-! ## Descent of DG functors preserving the null relations -/

section

variable {C₁ : Type*} [Category* C₁] {l : Cell C₁ → Prop} (P : DGF C₀ C₁)

variable (k l) in
def DGAdmissible : Prop :=
  ∀ X, (Test k) X → Null l (P.obj X)

lemma dgAdmissible (t : ∀ X, k X → Null l (P.obj X)) : DGAdmissible k l P := by
  intro X h
  exact isZero_Q_iff.mp (tests_of (exactCell_Q (k := l) |>.dg P)
    (fun Y y => isZero_Q_iff.mpr (t Y y)) X h)

lemma dg_null (h : DGAdmissible k l P) (a : Null k A) : Null l (P.obj A) :=
  P.thick h a

lemma dg_w (h : DGAdmissible k l P) (f : A ⟶ B) (a : W k f) : W l (P.mapHom f) :=
  P.weak h f a

lemma dg_inverts (h : DGAdmissible k l P) :
    (W k).IsInvertedBy (P.functor ⋙ Q l) :=
  fun _ _ f a => isIso_Q_map (dg_w P h f a)

@[implicit_reducible]
def dgLift (h : DGAdmissible k l P) : V k ⥤ V l :=
  lift (P.functor ⋙ Q l) (dg_inverts P h)

variable (h : DGAdmissible k l P)

lemma dgLift_obj :
    (dgLift P h).obj X = (Q l).obj (P.obj X.cell) := rfl

lemma dgLift_map (f : A ⟶ B) :
    (dgLift P h).map ((Q k).map f) = (Q l).map (P.mapHom f) :=
  lift_map _ (dg_inverts P h) _

instance : (dgLift P h).CommShift ℤ := by unfold dgLift; infer_instance

instance : (dgLift P h).IsTriangulated :=
  lift_triangulated (exactCell_Q.dg P) (dg_inverts P h)

lemma dgLift_commShift_hom (n : ℤ) :
    ((dgLift P h).commShiftIso n).hom.app X =
      (Q l).map (P.shiftIso X.cell n).hom := by
  refine (lift_commShift_hom _ (dg_inverts P h) n).trans ?_
  rw [Functor.commShiftIso_comp_hom_app, Q_commShift_hom]
  exact Category.comp_id _

lemma dgLift_commShift_inv (n : ℤ) :
    ((dgLift P h).commShiftIso n).inv.app X =
      (Q l).map (P.shiftIso X.cell n).inv := by
  refine (lift_commShift_inv _ (dg_inverts P h) n).trans ?_
  rw [Functor.commShiftIso_comp_inv_app, Q_commShift_inv]
  exact Category.id_comp _

variable {P} {P' : DGF C₀ C₁} (h' : DGAdmissible k l P')
  {a : ∀ X, P.obj X ⟶ P'.obj X}
  (w : P.Natural P' a)

include w in
lemma dgLift_natural (f : X ⟶ Y) :
    (dgLift P h).map f ≫ (Q l).map (a Y.cell) =
      (Q l).map (a X.cell) ≫ (dgLift P' h').map f := by
  refine naturality (dgLift P h) (dgLift P' h') (fun Z => (Q l).map (a Z.cell)) ?_ f
  intro X Y g
  rw [dgLift_map, dgLift_map]
  dsimp [dgLift_obj]
  rw [← (Q l).map_comp, ← (Q l).map_comp, w.comm]

def dgLiftNat (w : P.Natural P' a) :
    dgLift P h ⟶ dgLift P' h' where
  app X := (Q l).map (a X.cell)
  naturality _ _ f := dgLift_natural h h' w f

lemma dgLiftNat_app : (dgLiftNat h h' w).app X = (Q l).map (a X.cell) := rfl

instance : NatTrans.CommShift (dgLiftNat h h' w) ℤ where
  shift_comm n := by
    ext Z
    change ((dgLift P h).commShiftIso n).hom.app Z ≫
      ((Q l).map (a Z.cell))⟦n⟧' =
      (Q l).map (a (Z.cell.shift n)) ≫ ((dgLift P' h').commShiftIso n).hom.app Z
    rw [dgLift_commShift_hom, dgLift_commShift_hom, shift_Q_map]
    dsimp [dgLift_obj, shift_obj]
    rw [← (Q l).map_comp, ← (Q l).map_comp, w.shift]

variable (P) {C₂ : Type*} [Category* C₂] {m : Cell C₂ → Prop} (S : DGF C₁ C₂)
  (j : DGAdmissible l m S)

lemma dg_comp (h : DGAdmissible k l P) (j : DGAdmissible l m S) :
    DGAdmissible k m (P.comp S) :=
  fun _ a => dg_null S j (h _ a)

def dgLiftComp :
    dgLift P h ⋙ dgLift S j ≅ dgLift (P.comp S) (dg_comp P S h j) :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun f => by
    refine naturality (dgLift P h ⋙ dgLift S j)
      (dgLift (P.comp S) (dg_comp P S h j)) (fun _ => 𝟙 _) ?_ f
    intro A B g
    simp [dgLift_map, dgLift_obj])

lemma dgLiftComp_hom :
    (dgLiftComp P h S j).hom.app X = 𝟙 ((Q m).obj (S.obj (P.obj X.cell))) := rfl

lemma dgLiftComp_inv :
    (dgLiftComp P h S j).inv.app X = 𝟙 ((Q m).obj (S.obj (P.obj X.cell))) := rfl

instance : NatTrans.CommShift (dgLiftComp P h S j).hom ℤ where
  shift_comm n := by
    ext Z
    rw [NatTrans.comp_app, NatTrans.comp_app,
      Functor.whiskerRight_app, Functor.whiskerLeft_app]
    rw [Functor.commShiftIso_comp_hom_app, dgLift_commShift_hom, dgLift_commShift_hom,
      dgLift_commShift_hom, DGF.comp_shiftIso]
    simp [dgLiftComp_hom, dgLift_obj, dgLift_map, shift_obj]

variable {P}

def dgLiftIso (e : ∀ X, P.obj X ≅ P'.obj X)
    (we : P.Natural P' (fun X => (e X).hom)) :
    dgLift P h ≅ dgLift P' h' :=
  NatIso.ofComponents (fun X => (Q l).mapIso (e X.cell))
    (fun f => dgLift_natural h h' we f)

variable (e : ∀ X, P.obj X ≅ P'.obj X)
  (we : P.Natural P' (fun X => (e X).hom))

lemma dgLiftIso_hom :
    (dgLiftIso h h' e we).hom.app X = (Q l).map (e X.cell).hom := rfl

lemma dgLiftIso_inv :
    (dgLiftIso h h' e we).inv.app X = (Q l).map (e X.cell).inv := rfl

instance : NatTrans.CommShift (dgLiftIso h h' e we).hom ℤ :=
  inferInstanceAs (NatTrans.CommShift (dgLiftNat h h' we) ℤ)

end

end V

export V (Q)

register_simp_attr v_cells

end OAI.NumberTheory.Transcendence.PeriodRelations.LocalMotives
