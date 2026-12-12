module

public import OAI.NumberTheory.Transcendence.MixedTate.DA.Localization
public import OAI.NumberTheory.Transcendence.MixedTate.Tri.Thick
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.CategoryTheory.Center.Linear
public import Mathlib.RingTheory.Localization.FractionRing

/-!
# Triangulated category DAgm

The roof calculus, addition, rational structure, shift and triangulation.
All triangles are images of cell cone triangles up to isomorphism
(`DAgm.triangle_iff`).

`Q` commutes with shifts strictly on objects. A shifted motive's cell
is its cell shifted, definitionally.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory Limits

/-! ## A criterion for ℚ-linear categories -/

namespace RatLin

open scoped IsMulCommutative

variable {C : Type*} [Category* C] [Preadditive C]
  (h : ∀ (X : C) (n : ℕ), n ≠ 0 → IsIso (n • 𝟙 X))

include h in
lemma isoZ (X : C) (n : ℤ) (e : n ≠ 0) : IsIso (n • 𝟙 X) := by
  rcases n with n|n
  · have hn : n ≠ 0 := by simpa using e
    simpa using h X n hn
  · simpa using (Verdier.iso_neg_iff _).mpr (h X (n+1) (by omega))

def center : ℚ →+* CatCenter C :=
  IsLocalization.lift (M := nonZeroDivisors ℤ) (g := Linear.toCatCenter ℤ C)
    (fun z => (isUnit_iff_isIso _).mpr (by
      have hz : (z : ℤ) ≠ 0 := nonZeroDivisors.ne_zero z.prop
      have : ∀ X, IsIso (((Linear.toCatCenter ℤ C) z).app X) :=
        fun X => isoZ h X z hz
      exact @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ this))

/-- Inverting all positive multiples of all identities makes a
preadditive category rational linear. -/
@[implicit_reducible]
def linear : Linear ℚ C :=
  Linear.ofRingMorphism (center h)

end RatLin

namespace DAgm

open Cell Pretriangulated

variable {k : Type} [Field k] {A B : Cell (SmFT k)} {X Y : DAgm k}

lemma W_eq (k : Type) [Field k] : W k = weak Test := rfl

instance : (W k).IsMultiplicative := by rw [W_eq]; infer_instance
instance : (W k).RespectsIso := by rw [W_eq]; infer_instance
instance : (W k).HasTwoOutOfThreeProperty := by rw [W_eq]; infer_instance
instance : (W k).IsCompatibleWithShift ℤ := by rw [W_eq]; infer_instance

local instance : (Q k).IsLocalization (weak Test) := by rw [← W_eq]; infer_instance

/-! ## Addition, rational module -/

instance : Preadditive (DAgm k) := WeakLoc.preadditive Test (Q k)
instance : (Q k).Additive := WeakLoc.additive Test (Q k)

instance : HasZeroObject (DAgm k) := (Q k).hasZeroObject_of_additive

lemma isIso_nsmul (X : DAgm k) (n : ℕ) (hn : n ≠ 0) : IsIso (n • 𝟙 X) := by
  obtain ⟨A,rfl⟩ := Q_obj_surjective k X
  rw [← (Q k).map_id, ← (Q k).map_nsmul]
  exact isIso_Q_map (W_nsmul_id A n hn)

instance : Linear ℚ (DAgm k) := RatLin.linear isIso_nsmul

lemma additive_iff {D : Type*} [Category* D] [Preadditive D] (F : DAgm k ⥤ D) :
    F.Additive ↔ (Q k ⋙ F).Additive :=
  WeakLoc.additive_iff Test (Q k) F

lemma iso_Q_iff (f : A ⟶ B) : IsIso ((Q k).map f) ↔ W k f :=
  weakLoc_iso_iff Test (Q k) f

lemma isZero_Q_iff : IsZero ((Q k).obj A) ↔ Null A :=
  weakLoc_zero_iff Test (Q k)

lemma isZero_iff : IsZero X ↔ Null X.cell :=
  isZero_Q_iff (A := X.cell)

/-! ## Roof calculus -/

lemma roof (f : (Q k).obj A ⟶ (Q k).obj B) :
    ∃ (C : Cell (SmFT k)) (s : C ⟶ A) (g : C ⟶ B),
      W k s ∧ (Q k).map s ≫ f = (Q k).map g :=
  weakLoc_roof Test (Q k) f

lemma coroof (f : (Q k).obj A ⟶ (Q k).obj B) :
    ∃ (C : Cell (SmFT k)) (g : A ⟶ C) (s : B ⟶ C),
      W k s ∧ f ≫ (Q k).map s = (Q k).map g :=
  weakLoc_coroof Test (Q k) f

lemma Q_map_eq_iff (f g : A ⟶ B) :
    (Q k).map f = (Q k).map g ↔
      ∃ (C : Cell (SmFT k)) (s : C ⟶ A), W k s ∧ Homotopic (s ≫ f) (s ≫ g) :=
  weakLoc_map_eq_iff Test (Q k) f g

lemma Q_map_eq_iff_post (f g : A ⟶ B) :
    (Q k).map f = (Q k).map g ↔
      ∃ (C : Cell (SmFT k)) (s : B ⟶ C), W k s ∧ Homotopic (f ≫ s) (g ≫ s) :=
  weakLoc_map_eq_iff_post Test (Q k) f g

lemma Q_map_eq_of_homotopic {f g : A ⟶ B} :
    Homotopic f g → (Q k).map f = (Q k).map g :=
  weakLoc_homotopic Test (Q k) f g

attribute [local simp] Cell.functor_comp_obj

variable {D : Type*} [Category* D]

section

variable (F : Cell (SmFT k) ⥤ D) (p : (W k).IsInvertedBy F)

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

@[implicit_reducible] def functor : DAgm k ⥤ DAgm k :=
  lift _ (proof n)

def iso : Q k ⋙ functor n ≅ shiftFunctor _ n ⋙ Q k :=
  liftIso _ (proof n)

local instance : ((Functor.whiskeringLeft _ _ (DAgm k)).obj (Q k)).Full :=
  Localization.full_whiskeringLeft (Q k) (W k) _

local instance : ((Functor.whiskeringLeft _ _ (DAgm k)).obj (Q k)).Faithful :=
  Localization.faithful_whiskeringLeft (Q k) (W k) _

instance : HasShift (DAgm k) ℤ := HasShift.induced (Q k) ℤ functor iso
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

instance (n : ℤ) : (shiftFunctor (DAgm k) n).Additive :=
  WeakLoc.shift_additive Test (Q k) n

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

instance : Pretriangulated (DAgm k) :=
  WeakLoc.pretriangulated Test (Q k)

lemma exactCell_Q : ExactCell (Q k) :=
  WeakLoc.exactCell Test (Q k)

instance : IsTriangulated (DAgm k) :=
  WeakLoc.isTriangulated Test (Q k) exactCell_Q

/-- A cone triangle in motives.
Third map is **minus** the cell projection (following Mathlib's
sign convention). -/
@[implicit_reducible] def triangle (f : A ⟶ B) : Triangle (DAgm k) :=
  Triangle.mk ((Q k).map f) ((Q k).map (inCone f)) (- (Q k).map (πCone f))

@[simp] lemma triangle_obj₁ (f : A ⟶ B) : (triangle f).obj₁ = (Q k).obj A := rfl
@[simp] lemma triangle_obj₂ (f : A ⟶ B) : (triangle f).obj₂ = (Q k).obj B := rfl
@[simp] lemma triangle_obj₃ (f : A ⟶ B) : (triangle f).obj₃ = (Q k).obj (cone f) := rfl
@[simp] lemma triangle_mor₁ (f : A ⟶ B) : (triangle f).mor₁ = (Q k).map f := rfl
@[simp] lemma triangle_mor₂ (f : A ⟶ B) : (triangle f).mor₂ = (Q k).map (inCone f) := rfl
@[simp] lemma triangle_mor₃ (f : A ⟶ B) : (triangle f).mor₃ = -(Q k).map (πCone f) := rfl

lemma Q_triangle (f : A ⟶ B) : (Q k).mapTriangle.obj (coneTriangle f) = triangle f :=
  congrArg (Triangle.mk _ _)
    (show (Q k).map (-πCone f) ≫ 𝟙 _ = -(Q k).map (πCone f) by simp)

lemma triangle_distinguished (f : A ⟶ B) : triangle f ∈ distTriang (DAgm k) := by
  rw [← Q_triangle]
  exact exactCell_Q f

lemma triangle_iff (R : Triangle (DAgm k)) :
    R ∈ distTriang (DAgm k) ↔
      ∃ (A B : Cell (SmFT k)) (f : A ⟶ B), Nonempty (R ≅ triangle f) := by
  simpa only [Q_triangle] using WeakLoc.triangle_iff Test (Q k) exactCell_Q R

/-! ## Descent of exact functors

Lift any exact realization on cells which vanishes on `Test`. -/

lemma inverts_of_exact
    [HasZeroObject D] [Preadditive D] [HasShift D ℤ]
    [∀ (n : ℤ), (shiftFunctor D n).Additive] [Pretriangulated D]
    {F : Cell (SmFT k) ⥤ D} [F.CommShift ℤ]
    (h : ExactCell F) (t : ∀ X, Test X → IsZero (F.obj X)) :
    (W k).IsInvertedBy F :=
  h.inverts_weak t

variable [HasShift D ℤ]

section

variable {F : Cell (SmFT k) ⥤ D} [F.CommShift ℤ]
  {R : DAgm k ⥤ D} (e : Q k ⋙ R ≅ F)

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
    letI := descCommShift e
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

variable (F : Cell (SmFT k) ⥤ D) [F.CommShift ℤ] (p : (W k).IsInvertedBy F)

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

lemma triangulated_iff (R : DAgm k ⥤ D) [R.CommShift ℤ] :
    R.IsTriangulated ↔ ExactCell (Q k ⋙ R) :=
  WeakLoc.triangulated_iff Test _ exactCell_Q R

variable {R : DAgm k ⥤ D} {F : Cell (SmFT k) ⥤ D} [F.CommShift ℤ]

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

/-! ## Descent of DG functors preserving the null relations -/

section

variable {l : Type} [Field l] (P : DGF (SmFT k) (SmFT l))

def DGAdmissible : Prop :=
  ∀ X, Test X → Null (P.obj X)

lemma dg_null (h : DGAdmissible P) (a : Null A) : Null (P.obj A) :=
  P.thick h a

lemma dg_w (h : DGAdmissible P) (f : A ⟶ B) (a : W k f) : W l (P.mapHom f) :=
  P.weak h f a

lemma dg_inverts (h : DGAdmissible P) :
    (W k).IsInvertedBy (P.functor ⋙ Q l) :=
  fun _ _ f a => isIso_Q_map (dg_w P h f a)

@[implicit_reducible]
def dgLift (h : DGAdmissible P) : DAgm k ⥤ DAgm l :=
  lift (P.functor ⋙ Q l) (dg_inverts P h)

variable (h : DGAdmissible P)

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

variable {P} {P' : DGF (SmFT k) (SmFT l)} (h' : DGAdmissible P')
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

variable (P) {m : Type} [Field m] (S : DGF (SmFT l) (SmFT m))
  (j : DGAdmissible S)

lemma dg_comp (h : DGAdmissible P) (j : DGAdmissible S) :
    DGAdmissible (P.comp S) :=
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

end DAgm

end OAI.NumberTheory.Transcendence
