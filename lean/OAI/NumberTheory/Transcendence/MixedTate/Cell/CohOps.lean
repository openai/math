module

public import OAI.NumberTheory.Transcendence.MixedTate.Cell.CohNat
public import OAI.NumberTheory.Transcendence.Geo.Cx.Fiber

/-!
# Cohomology of cells: singleton, shift and cone

With our totalization conventions, shifting a cell by `s` simply
reindexes cochains (with sign on d, but **no** sign in the formula of
the isomorphism). The cochains on a cone are the fiber, again no
sign. On cohomology the boundary of `coneLES` is **minus** projection
pullback; this agrees with `Cx.fiber.δ`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory Opposite
universe v u w z

/-! ### Some iso API for Cx -/

namespace Cx
variable {X Y : Cx.{u}} {i : ℤ}

section
variable (e : X ≅ Y)

@[simp] lemma iso_hom_inv_H_apply (x : X.H i) :
    e.inv.H i (e.hom.H i x) = x := by
  rw [← AddMonoidHom.comp_apply, ← comp_H, e.hom_inv_id, id_H]; rfl

@[simp] lemma iso_inv_hom_H_apply (y : Y.H i) :
    e.hom.H i (e.inv.H i y) = y := iso_hom_inv_H_apply e.symm y

def isoHEquiv (i : ℤ) : X.H i ≃+ Y.H i where
  __ := e.hom.H i
  invFun := e.inv.H i
  left_inv := iso_hom_inv_H_apply e
  right_inv := iso_inv_hom_H_apply e

@[simp] lemma isoHEquiv_apply (x : X.H i) : isoHEquiv e i x = e.hom.H i x := rfl

@[simp] lemma isoHEquiv_symm_apply (y : Y.H i) :
    (isoHEquiv e i).symm y = e.inv.H i y := rfl
end


/-- An iso of complexes from degreewise equivalences; both maps
definitionally those of the given equivalences. -/
@[simps! hom_f_apply inv_f_apply]
def isoOfEquiv (e : ∀ i, X.E i ≃+ Y.E i)
    (h : ∀ {i j} (w : i+1=j) x, Y.d w (e i x) = e j (X.d w x)) : X ≅ Y where
  hom := ⟨fun i => (e i).toAddMonoidHom, h⟩
  inv := ⟨fun i => (e i).symm.toAddMonoidHom, by
    intro i j w x
    change X.d w ((e i).symm x) = (e j).symm _
    apply (e j).injective
    rw [← h, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]⟩
  hom_inv_id := Hom.ext fun i _ => (e i).symm_apply_apply _
  inv_hom_id := Hom.ext fun i _ => (e i).apply_symm_apply _

section square
variable {A : Cx.{u}} {B : Cx.{v}} {C : Cx.{w}} {D : Cx.{z}}
  {f : A ⟶ₖ C} {g : B ⟶ₖ D} {a : A ⟶ₖ B} {b : C ⟶ₖ D}

lemma square_f (w : g.comp a = b.comp f) (i : ℤ) :
    (g.f i).comp (a.f i) = (b.f i).comp (f.f i) :=
  congrArg (fun x => x.f i) w

lemma square_f_apply (w : g.comp a = b.comp f) (x : A.E i) :
    g.f i (a.f i x) = b.f i (f.f i x) :=
  DFunLike.congr_fun (square_f w i) x

lemma square_H (w : g.comp a = b.comp f) (i : ℤ) :
    (g.H i).comp (a.H i) = (b.H i).comp (f.H i) := by
  rw [← Hom.comp_H, w, Hom.comp_H]

lemma square_H_apply (w : g.comp a = b.comp f) (x : A.H i) :
    g.H i (a.H i x) = b.H i (f.H i x) :=
  DFunLike.congr_fun (square_H w i) x
end square

section
variable {U V : Cx.{v}} {f : X ⟶ₖ U} {g : Y ⟶ₖ V} (a : X ≅ Y) (b : U ≅ V)

lemma square_inv (w : g.comp a.hom = b.hom.comp f) :
    f.comp a.inv = b.inv.comp g := by
  ext i x
  apply (iso_bijective b i).1
  simp [← square_f_apply w]

@[simps hom inv]
def fiber.mapIso (w : g.comp a.hom = b.hom.comp f) : fiber f ≅ fiber g where
  hom := map a.hom b.hom w
  inv := map a.inv b.inv (square_inv a b w)
  hom_inv_id := by ext <;> simp
  inv_hom_id := by ext <;> simp

end

end Cx

namespace Cell
open ZArrow Cx

variable {C : Type u} [Category.{v} C] (P : Cᵒᵖ ⥤ Cx.{w}) {Q : Cᵒᵖ ⥤ Cx.{z}}
  {X Y : C} {A B : Cell C} {i j k : ℤ} (R : Type*) [Ring R]

lemma coh_ext' {x y : (A.coh P).E i}
    (h : ∀ a q, A.deg a + q = i → x.val a q = y.val a q) : x = y := by
  ext a q
  by_cases e : A.deg a + q = i
  · exact h a q e
  · rw [x.supp _ _ e, y.supp _ _ e]

@[simp] lemma val_reindex (e : i = j) (x : (A.coh P).E i) (a q) :
    ((A.coh P).reindex e x).val a q = x.val a q := by subst j; rfl

def cohEEquiv (A : Cell C) (P : Cᵒᵖ ⥤ Cx.{w}) (i : ℤ) :
    (A.coh P).E i ≃+ (∀ a, (P.obj (op (A.X a))).E (i - A.deg a)) where
  toFun x a := x.val a _
  map_add' _ _ := rfl
  invFun y := ⟨fun a q =>
    if h : i - A.deg a = q then (P.obj _).reindex h (y a) else 0,
    fun _ _ _ => dite_eq_right (by omega)⟩
  right_inv := by intro; funext; simp
  left_inv := by
    intro x
    apply coh_ext'
    intro a q e
    obtain rfl : q = i - A.deg a := by omega
    simp

@[simp] lemma cohEEquiv_apply (x : (A.coh P).E i) (a) :
    A.cohEEquiv P i x a = x.val a _ := rfl

@[simp] lemma val_cohEEquiv_symm (y : ∀ a, (P.obj (op (A.X a))).E (i - A.deg a)) (a) :
    ((A.cohEEquiv P i).symm y).val a (i - A.deg a) = y a :=
  congrFun ((A.cohEEquiv P i).apply_symm_apply y) a

/-! ### Singleton -/

def cohSingleHom (X : C) : (single X).coh P ⟶ P.obj (op X) where
  f i := (single X).ev P i () i
  comm h x := by rw [ev_apply, ev_apply]; simp [val_d' h x () h]

def cohSingleIso (X : C) : (single X).coh P ≅ P.obj (op X) :=
  Cx.Hom.toIso (cohSingleHom P X) (fun i => by
    change Function.Bijective (fun x : ((single X).coh P).E i => x.val () i)
    constructor
    · intro x y h
      apply coh_ext'
      rintro ⟨⟩ q e
      obtain rfl : q = i := by simpa using e
      exact h
    · intro y
      refine ⟨⟨fun _ q => if h : i = q then (P.obj _).reindex h y else 0, ?_⟩, by simp⟩
      intro _ q e
      simp only [single_deg, zero_add] at e
      exact dite_eq_right (Ne.symm e))

@[simp] lemma cohSingleIso_hom_apply (x : ((single X).coh P).E i) :
    (cohSingleIso P X).hom.f i x = x.val () i := rfl

@[simp] lemma cohSingleIso_inv_apply (x : (P.obj (op X)).E i) (a) :
    ((cohSingleIso P X).inv.f i x).val a i = x :=
  iso_inv_hom_apply (cohSingleIso P X) x

lemma cohSingleIso_linear [ScalarF R P] (X : C) :
    (cohSingleIso P X).hom.Linear R := fun _ _ _ => rfl

@[reassoc] lemma cohSingleIso_naturality (f : X ⟶ Y) :
    pull P (singleMap f) ≫ (cohSingleIso P X).hom =
      (cohSingleIso P Y).hom ≫ P.map f.op := by
  ext; simp [val_pull]

variable {D : Type*} [Category* D] (F : C ⥤ D) {S : Dᵒᵖ ⥤ Cx.{z}}

attribute [local simp] functor_comp_obj functor_op_obj_op

lemma cohSingleIso_nat (α : NatX P Q) (X : C) :
    (cohSingleIso Q X).hom.comp ((single X).cohNat α) =
      (α.app (op X)).comp (cohSingleIso P X).hom := rfl

lemma cohSingleIso_along (α : NatX P (F.op ⋙ S)) (X : C) :
    (cohSingleIso S (F.obj X)).hom.comp
        ((pull S (mapSingleIso F X).inv).comp ((single X).cohAlong F α)) =
      (α.app (op X)).comp (cohSingleIso P X).hom := by
  ext; simp [val_pull]

/-! ### Shift -/

section Shift
variable (s : ℤ)

def eShift (A : Cell C) (P : Cᵒᵖ ⥤ Cx) {s : ℤ} (h : s + j = i) :
    ((A.shift s).coh P).E i ≃+ (A.coh P).E j where
  toFun x := ⟨x.val, fun _ _ _ => x.supp _ _ (by simp only [shift_deg]; omega)⟩
  invFun x := ⟨x.val, fun _ _ _ => x.supp _ _ (by simp only [shift_deg] at *; omega)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

@[simp] lemma eShift_val {s : ℤ} (h : s + j = i) (x : ((A.shift s).coh P).E i) :
    (A.eShift P h x).val = x.val := rfl

@[simp] lemma eShift_symm_val {s : ℤ} (h : s + j = i) (x : (A.coh P).E j) :
    ((A.eShift P h).symm x).val = x.val := rfl

lemma eShift_d {s i' j' : ℤ} (h : s + j = i) (h' : s + j' = i')
    (w : i+1=i') (x : ((A.shift s).coh P).E i) :
    A.eShift P h' (((A.shift s).coh P).d w x) =
      sign s • (A.coh P).d (by omega) (A.eShift P h x) := by
  ext
  simp [val_d, sign_add, smul_add, Finset.smul_sum, ← mul_smul, mul_comm (sign s)]

def cohShiftIso (A : Cell C) (P : Cᵒᵖ ⥤ Cx.{w}) (s : ℤ) :
    (A.shift s).coh P ≅ (A.coh P).shift (-s) :=
  isoOfEquiv
    (fun i => A.eShift P (show s + (i + -s) = i by omega))
    (by
      intro i j w x
      change sign (-s) • (A.coh P).d _ (A.eShift P _ x) = A.eShift P _ _
      rw [sign_neg]; exact (eShift_d ..).symm)

@[simp] lemma cohShiftIso_hom_val (x : ((A.shift s).coh P).E i) (a q) :
    (shift.val ((A.cohShiftIso P s).hom.f i x)).val a q = x.val a q := rfl

@[simp] lemma cohShiftIso_inv_val (x : ((A.coh P).shift (-s)).E i) (a q) :
    ((A.cohShiftIso P s).inv.f i x).val a q = (shift.val x).val a q := rfl

lemma cohShiftIso_linear [ScalarF R P] :
    (A.cohShiftIso P s).hom.Linear R := fun _ _ _ => rfl

lemma cohShiftIso_naturality (f : A ⟶ B) :
    (A.cohShiftIso P s).hom.comp (pull P (shiftMap f s)) =
      ((pull P f).shift _).comp (B.cohShiftIso P s).hom := rfl

lemma cohShiftIso_nat (α : NatX P Q) :
    (A.cohShiftIso Q s).hom.comp ((A.shift s).cohNat α) =
      ((A.cohNat α).shift _).comp (A.cohShiftIso P s).hom := rfl

@[simp] lemma val_pull_mapShiftIso_hom (x : (((A.map F).shift s).coh S).E i) (a q) :
    ((pull S (A.mapShiftIso F s).hom).f i x).val a q = x.val a q := by
  simpa using (A.mapShiftIso_hom_spot F s a).toRow.val_pull x q

@[simp] lemma val_pull_mapShiftIso_inv (x : (((A.shift s).map F).coh S).E i) (a q) :
    ((pull S (A.mapShiftIso F s).inv).f i x).val a q = x.val a q := by
  simpa using (A.mapShiftIso_inv_spot F s a).toRow.val_pull x q

lemma cohShiftIso_along (α : NatX P (F.op ⋙ S)) :
    ((A.map F).cohShiftIso S s).hom.comp
        ((pull S (A.mapShiftIso F s).inv).comp ((A.shift s).cohAlong F α)) =
      ((A.cohAlong F α).shift _).comp (A.cohShiftIso P s).hom := by
  apply Cx.Hom.ext
  intro i x
  apply shift.ext
  ext; simp

def HShift (A : Cell C) (P : Cᵒᵖ ⥤ Cx) {s : ℤ} (h : s + j = i) :
    ((A.shift s).coh P).H i ≃+ (A.coh P).H j :=
  (isoHEquiv (A.cohShiftIso P s) i).trans (shift.HEquiv _ (by omega))

variable {s} (h : s + j = i)

lemma HShift_apply (x : ((A.shift s).coh P).H i) :
    A.HShift P h x =
      shift.HEquiv _ (by omega) ((A.cohShiftIso P s).hom.H i x) := rfl

lemma eShift_cycle (x : ((A.shift s).coh P).E i) :
    (A.coh P).Cycle (A.eShift P h x) ↔ ((A.shift s).coh P).Cycle x := by
  rw [cycle_iff rfl, cycle_iff rfl,
    ← (A.eShift P (show s + (j+1) = i+1 by omega)).map_eq_zero_iff,
    eShift_d P h, sign_smul_eq_zero]

@[simp] lemma HShift_cl {x : ((A.shift s).coh P).E i}
    (hx : ((A.shift s).coh P).Cycle x) :
    A.HShift P h (((A.shift s).coh P).cl x) = (A.coh P).cl (A.eShift P h x) := by
  rw [HShift_apply, Cx.Hom.H_cl _ hx, shift.HEquiv_cl _ (hx.map _), reindexH_cl]
  congr 1
  ext; simp

@[simp] lemma HShift_reindex (g : k = i) (x : ((A.shift s).coh P).H k) :
    A.HShift P h (((A.shift s).coh P).reindexH g x) = A.HShift P (by omega) x := by
  cases g; rfl

@[simp] lemma reindex_HShift (g : j = k) (x : ((A.shift s).coh P).H i) :
    (A.coh P).reindexH g (A.HShift P h x) = A.HShift P (by omega) x := by
  cases g; rfl

@[simp] lemma HShift_smul [ScalarF R P] (r : R) (x : ((A.shift s).coh P).H i) :
    A.HShift P h (r • x) = r • A.HShift P h x := by
  rw [HShift_apply, (cohShiftIso_linear P R s).H_smul, shift.HEquiv_smul, HShift_apply]

@[simp] lemma HShift_symm_smul [ScalarF R P] (r : R) (x : (A.coh P).H j) :
    (A.HShift P h).symm (r • x) = r • (A.HShift P h).symm x := by
  apply (A.HShift P h).injective; simp

def HShiftLinear (A : Cell C) (P : Cᵒᵖ ⥤ Cx) (R : Type*) [Ring R] [ScalarF R P]
    (h : s + j = i) :
    ((A.shift s).coh P).H i ≃ₗ[R] (A.coh P).H j :=
  { A.HShift P h with map_smul' := HShift_smul P R h }

@[simp] lemma HShiftLinear_apply [ScalarF R P] (x : ((A.shift s).coh P).H i) :
    A.HShiftLinear P R h x = A.HShift P h x := rfl

@[simp] lemma HShiftLinear_symm_apply [ScalarF R P] (x : (A.coh P).H j) :
    (A.HShiftLinear P R h).symm x = (A.HShift P h).symm x := rfl

lemma HShift_naturality (f : A ⟶ B) (x : ((B.shift s).coh P).H i) :
    A.HShift P h ((pull P (shiftMap f s)).H i x) =
      (pull P f).H j (B.HShift P h x) := by
  rw [HShift_apply, square_H_apply (cohShiftIso_naturality P s f),
    Cx.Hom.HEquiv_shift, HShift_apply]

lemma HShift_nat (α : NatX P Q) (x : ((A.shift s).coh P).H i) :
    A.HShift Q h (((A.shift s).cohNat α).H i x) =
      (A.cohNat α).H j (A.HShift P h x) := by
  rw [HShift_apply, square_H_apply (cohShiftIso_nat P s α), Cx.Hom.HEquiv_shift, HShift_apply]

lemma HShift_along (α : NatX P (F.op ⋙ S)) (x : ((A.shift s).coh P).H i) :
    (A.map F).HShift S h
        ((pull S (A.mapShiftIso F s).inv).H i (((A.shift s).cohAlong F α).H i x)) =
      (A.cohAlong F α).H j (A.HShift P h x) := by
  rw [← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H, HShift_apply,
    square_H_apply (cohShiftIso_along P F s α), Cx.Hom.HEquiv_shift, HShift_apply]

lemma HShift_zero (x : (A.coh P).H i) :
    A.HShift P (zero_add i) ((pull P A.shiftZeroIso.hom).H i x) = x := by
  obtain ⟨x, hx, rfl⟩ := cl_surj x
  rw [Cx.Hom.H_cl _ hx, HShift_cl _ _ (hx.map _)]
  congr 1; ext; simp [val_pull]

lemma HShift_add {s t : ℤ} (h : s + k = j) (g : t + j = i)
    (x : (((A.shift s).shift t).coh P).H i) :
    A.HShift P (by omega) ((pull P (A.shiftAddIso s t).hom).H i x) =
      A.HShift P h ((A.shift s).HShift P g x) := by
  obtain ⟨x, hx, rfl⟩ := cl_surj x
  rw [Cx.Hom.H_cl _ hx, HShift_cl _ _ (hx.map _), HShift_cl _ _ hx,
    HShift_cl _ _ ((eShift_cycle ..).mpr hx)]
  congr 1; ext; simp [val_pull]

end Shift

/-! ### Cone -/

section Cone
variable (f : A ⟶ B)

open Sum
local notation "inl₀" => @Sum.inl (no_index _) (no_index _)
local notation "inr₀" => @Sum.inr (no_index _) (no_index _)

def eCone (i : ℤ) :
    ((cone f).coh P).E i ≃+ (fiber (pull P f)).E i where
  toFun x := fiber.mk
    ⟨fun b => x.val (inr b), fun b => x.supp (inr b)⟩
    ⟨fun a => x.val (inl a), fun a _ _ => x.supp (inl a) _ (by simp only [cone_deg_inl]; omega)⟩
  invFun y :=
    { val := by
        rintro (a|b)
        · exact (fiber.snd y).val a
        · exact (fiber.fst y).val b
      supp := by
        rintro (a|b) q h
        · exact (fiber.snd y).supp a q (by simp only [cone_deg_inl] at h; omega)
        · exact (fiber.fst y).supp b q h }
  left_inv x := by ext a; cases a <;> rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

@[simp] lemma val_fst_eCone (x : ((cone f).coh P).E i) (b q) :
    (fiber.fst (eCone P f i x)).val b q = x.val (inr b) q := rfl

@[simp] lemma val_snd_eCone (x : ((cone f).coh P).E i) (a q) :
    (fiber.snd (eCone P f i x)).val a q = x.val (inl a) q := rfl

def cohConeIso : (cone f).coh P ≅ fiber (pull P f) :=
  isoOfEquiv (eCone P f) (by
    intro i j h x
    apply fiber.ext
    · ext
      simp [val_d, Fintype.sum_sum_type]
    · ext
      simp [val_d, val_pull, Fintype.sum_sum_type]
      rw [sub_eq_add_neg, neg_add]; ac_rfl)

@[simp] lemma val_fst_cohConeIso (x : ((cone f).coh P).E i) (b q) :
    (fiber.fst ((cohConeIso P f).hom.f i x)).val b q = x.val (inr b) q := rfl
@[simp] lemma val_snd_cohConeIso (x : ((cone f).coh P).E i) (a q) :
    (fiber.snd ((cohConeIso P f).hom.f i x)).val a q = x.val (inl a) q := rfl

@[simp] lemma val_cohConeIso_inv_inl (y : (fiber (pull P f)).E i) (a q) :
    ((cohConeIso P f).inv.f i y).val (inl₀ a) q = (fiber.snd y).val a q := rfl
@[simp] lemma val_cohConeIso_inv_inr (y : (fiber (pull P f)).E i) (b q) :
    ((cohConeIso P f).inv.f i y).val (inr₀ b) q = (fiber.fst y).val b q := rfl

instance [ScalarF R P] : Fact ((pull P f).Linear R) := ⟨pull_linear P R f⟩

lemma cohConeIso_linear [ScalarF R P] :
    (cohConeIso P f).hom.Linear R := fun _ _ _ => rfl

@[simp] lemma val_pull_inCone (x : ((cone f).coh P).E i) (b q) :
    ((pull P (inCone f)).f i x).val b q = x.val (inr b) q := by
  simp [val_pull, Fintype.sum_sum_type]

@[simp] lemma val_pull_πCone_inl (x : ((A.shift 1).coh P).E i) (a q) :
    ((pull P (πCone f)).f i x).val (inl₀ a) q = x.val a q := by simp [val_pull]

@[simp] lemma val_pull_πCone_inr (x : ((A.shift 1).coh P).E i) (b q) :
    ((pull P (πCone f)).f i x).val (inr₀ b) q = 0 := by simp [val_pull]

lemma cohConeIso_π :
    (fiber.π _).comp (cohConeIso P f).hom = pull P (inCone f) := by ext; simp

lemma cohConeIso_ι :
    (cohConeIso P f).hom.comp (pull P (πCone f)) =
      (fiber.ι _).comp (A.cohShiftIso P 1).hom := by
  ext <;> simp

lemma cohConeIso_nat (α : NatX P Q) :
    (cohConeIso Q f).hom.comp ((cone f).cohNat α) =
      (fiber.map _ _ (cohNat_naturality α f)).comp (cohConeIso P f).hom := rfl

variable {A' B' : Cell C} (g : A' ⟶ B') (a : A ⟶ A') (b : B ⟶ B')
  (w : a ≫ g = f ≫ b)

lemma pull_square (w : a ≫ g = f ≫ b) :
    (pull P f).comp (pull P b) = (pull P a).comp (pull P g) := by
  change pull P b ≫ pull P f = pull P g ≫ pull P a
  rw [← pull_comp, ← pull_comp, w]

lemma cohConeIso_naturality :
    (cohConeIso P f).hom.comp (pull P (coneMap f g a b w)) =
      (fiber.map _ _ (pull_square P f g a b w)).comp (cohConeIso P g).hom := by
  ext <;> simp [val_pull, Fintype.sum_sum_type]

@[simp] lemma val_pull_mapConeIso_hom_inl
    (x : ((cone (mapMap F f)).coh S).E i) (c q) :
    ((pull S (mapConeIso F f).hom).f i x).val (inl₀ c) q = x.val (inl c) q := by
  simpa using (mapConeIso_hom_spot_inl F f c).toRow.val_pull x q
@[simp] lemma val_pull_mapConeIso_hom_inr
    (x : ((cone (mapMap F f)).coh S).E i) (c q) :
    ((pull S (mapConeIso F f).hom).f i x).val (inr₀ c) q = x.val (inr c) q := by
  simpa using (mapConeIso_hom_spot_inr F f c).toRow.val_pull x q
@[simp] lemma val_pull_mapConeIso_inv_inl
    (x : (((cone f).map F).coh S).E i) (c q) :
    ((pull S (mapConeIso F f).inv).f i x).val (inl₀ c) q = x.val (inl c) q := by
  simpa using (mapConeIso_inv_spot_inl F f c).toRow.val_pull x q
@[simp] lemma val_pull_mapConeIso_inv_inr
    (x : (((cone f).map F).coh S).E i) (c q) :
    ((pull S (mapConeIso F f).inv).f i x).val (inr₀ c) q = x.val (inr c) q := by
  simpa using (mapConeIso_inv_spot_inr F f c).toRow.val_pull x q

lemma cohConeIso_along (α : NatX P (F.op ⋙ S)) :
    (cohConeIso S (mapMap F f)).hom.comp
        ((pull S (mapConeIso F f).inv).comp ((cone f).cohAlong F α)) =
      (fiber.map _ _ (cohAlong_naturality F α f)).comp (cohConeIso P f).hom := by
  ext <;> simp

def coneδ ⦃i j : ℤ⦄ (h : i+1=j) :
    (A.coh P).H i →+ ((cone f).coh P).H j :=
  -((pull P (πCone f)).H j).comp (A.HShift P (by omega)).symm.toAddMonoidHom

lemma coneδ_apply (h : i+1=j) (x : (A.coh P).H i) :
    coneδ P f h x =
      - (pull P (πCone f)).H j ((A.HShift P (by omega)).symm x) := rfl

lemma coneδ_HShift (h : i+1=j) (x : ((A.shift 1).coh P).H j) :
    coneδ P f h (A.HShift P (by omega) x) = -(pull P (πCone f)).H j x := by
  rw [coneδ_apply, AddEquiv.symm_apply_apply]

@[simp] lemma coneδ_smul [ScalarF R P] (h : i+1=j) (r : R) (x : (A.coh P).H i) :
    coneδ P f h (r • x) = r • coneδ P f h x := by
  rw [coneδ_apply, HShift_symm_smul, (pull_linear P R _).H_smul, coneδ_apply, smul_neg]

lemma cohConeIso_coneδ (h : i+1=j) (x : (A.coh P).H i) :
    (cohConeIso P f).hom.H j (coneδ P f h x) = fiber.δ (pull P f) h x := by
  obtain ⟨x, rfl⟩ := (A.HShift P (show 1 + i = j by omega)).surjective x
  rw [coneδ_HShift, map_neg, square_H_apply (cohConeIso_ι ..), HShift_apply, fiber.δ_HEquiv]

lemma cohConeIso_π_H (x : ((cone f).coh P).H i) :
    (fiber.π _).H i ((cohConeIso P f).hom.H i x) = (pull P (inCone f)).H i x := by
  rw [← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H, cohConeIso_π]

lemma coneLES : LES (pull P (inCone f)).H (pull P f).H (coneδ P f) where
  left {_ _} h :=
    (AddMonoidHom.exact_iff_of_surjective_of_bijective_of_injective
      _ _ _ _ (.id _) ((cohConeIso P f).hom.H _) (.id _)
      (by exact DFunLike.ext _ _ (fun x => (cohConeIso_coneδ P f h x).symm))
      (by exact DFunLike.ext _ _ (cohConeIso_π_H P f))
      Function.surjective_id (iso_qiso _ _) Function.injective_id).mpr
        ((fiber.les (pull P f)).left h)
  mid _ :=
    (AddMonoidHom.exact_iff_of_surjective_of_bijective_of_injective
      _ _ _ _ ((cohConeIso P f).hom.H _) (.id _) (.id _)
      (by exact DFunLike.ext _ _ (cohConeIso_π_H P f)) (by rfl)
      (iso_qiso _ _).2 Function.bijective_id Function.injective_id).mpr
        ((fiber.les (pull P f)).mid _)
  right {_ _} h :=
    (AddMonoidHom.exact_iff_of_surjective_of_bijective_of_injective
      _ _ _ _ (.id _) (.id _) ((cohConeIso P f).hom.H _) (by rfl)
      (by exact DFunLike.ext _ _ (fun x => (cohConeIso_coneδ P f h x).symm))
      Function.surjective_id Function.bijective_id (iso_qiso _ _).1).mpr
        ((fiber.les (pull P f)).right h)

lemma qiso_pull_iff :
    (pull P f).Qiso ↔ ((cone f).coh P).Acyclic :=
  (coneLES P f).bijective_g_iff

/-- To compare long exact sequences, exhibit compatibility with the
map of fibers. -/
lemma coneLES_maps {U V : Cell D} (g : U ⟶ V)
    (u : A.coh P ⟶ₖ U.coh S) (v : B.coh P ⟶ₖ V.coh S)
    (t : (cone f).coh P ⟶ₖ (cone g).coh S)
    (h : (pull S g).comp v = u.comp (pull P f))
    (k : (cohConeIso S g).hom.comp t =
      (fiber.map v u h).comp (cohConeIso P f).hom) :
    (coneLES P f).Maps (coneLES S g) t.H v.H u.H where
  comm_g := square_H h
  comm_f := square_H (by
    rw [← cohConeIso_π, ← cohConeIso_π, Cx.Hom.comp_assoc, k,
      ← Cx.Hom.comp_assoc, fiber.π_map, Cx.Hom.comp_assoc])
  comm_δ i j e := by
    ext x
    apply (iso_qiso (cohConeIso S g) j).1
    rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, cohConeIso_coneδ,
      square_H_apply k, cohConeIso_coneδ]
    exact fiber.naturality v u h e x

lemma coneLES_nat (α : NatX P Q) :
    (coneLES P f).Maps (coneLES Q f)
      ((cone f).cohNat α).H (B.cohNat α).H (A.cohNat α).H :=
  coneLES_maps _ _ _ _ _ _ _ (cohConeIso_nat P f α)

lemma coneLES_naturality :
    (coneLES P g).Maps (coneLES P f)
      (pull P (coneMap f g a b w)).H (pull P b).H (pull P a).H :=
  coneLES_maps _ _ _ _ _ _ _ (cohConeIso_naturality P f g a b w)

lemma coneLES_along (α : NatX P (F.op ⋙ S)) :
    (coneLES P f).Maps (coneLES S (mapMap F f))
      ((pull S (mapConeIso F f).inv).comp ((cone f).cohAlong F α)).H
      (B.cohAlong F α).H (A.cohAlong F α).H :=
  coneLES_maps _ _ _ _ _ _ _ (cohConeIso_along P F f α)

lemma qiso_pull_coneMap (ha : (pull P a).Qiso) (hb : (pull P b).Qiso) :
    (pull P (coneMap f g a b w)).Qiso :=
  (coneLES_naturality P f g a b w).left hb ha

lemma coneShortExact : ShortExact (pull P (πCone f)) (pull P (inCone f)) where
  inj i := by
    intro x y h
    apply (iso_bijective (A.cohShiftIso P 1) i).1
    apply (fiber.shortExact (pull P f)).inj i
    rw [← square_f_apply (cohConeIso_ι ..),
      ← square_f_apply (cohConeIso_ι ..), h]
  surj i := by
    rw [← cohConeIso_π]
    exact ((fiber.shortExact (pull P f)).surj i).comp (iso_bijective (cohConeIso P f) i).2
  exact i :=
    (AddMonoidHom.exact_iff_of_surjective_of_bijective_of_injective _ _ _ _
      ((A.cohShiftIso P 1).hom.f i) ((cohConeIso P f).hom.f i) (.id _)
      (by exact square_f (cohConeIso_ι P f).symm _)
      (by exact congrArg (fun g => g.f i) (cohConeIso_π P f))
      (iso_bijective _ _).2 (iso_bijective _ _) Function.injective_id).mpr
        ((fiber.shortExact (pull P f)).exact i)

lemma coneShortExact_δ (h : i+1=j) (x : (B.coh P).H i) :
    A.HShift P (by omega) ((coneShortExact P f).δ h x) = (pull P f).H i x := by
  rw [HShift_apply, ← (coneShortExact P f).naturality (fiber.shortExact _)
    (A.cohShiftIso P 1).hom (cohConeIso P f).hom (.id _)
    (cohConeIso_ι P f).symm (cohConeIso_π P f), fiber.shortExact_δ, Cx.Hom.id_H]
  rfl

end Cone

/-! ### Pairs -/

section Pair
open Sum
variable (f : Y ⟶ X)

/-- Identify pair cohomology with the fiber on coefficients. -/
def cohPairIso : (pair f).coh P ≅ fiber (P.map f.op) :=
  cohConeIso P _ ≪≫ fiber.mapIso (cohSingleIso P X) (cohSingleIso P Y)
    (cohSingleIso_naturality P f).symm

@[simp] lemma fst_cohPairIso (x : ((pair f).coh P).E i) :
    fiber.fst ((cohPairIso P f).hom.f i x) = x.val (inr ()) i := rfl

@[simp] lemma snd_cohPairIso (x : ((pair f).coh P).E i) :
    fiber.snd ((cohPairIso P f).hom.f i x) = x.val (inl ()) (i-1) := rfl

@[simp] lemma cohPairIso_inv_inl (y : (fiber (P.map f.op)).E i) (a) :
    ((cohPairIso P f).inv.f i y).val (inl a) (i-1) = fiber.snd y := by
  change fiber.snd ((cohPairIso P f).hom.f i ((cohPairIso P f).inv.f i y)) = _
  rw [iso_inv_hom_apply]

@[simp] lemma cohPairIso_inv_inr (y : (fiber (P.map f.op)).E i) (a) :
    ((cohPairIso P f).inv.f i y).val (inr a) i = fiber.fst y := by
  change fiber.fst ((cohPairIso P f).hom.f i ((cohPairIso P f).inv.f i y)) = _
  rw [iso_inv_hom_apply]

lemma cohPairIso_linear [ScalarF R P] [Fact ((P.map f.op).Linear R)] :
    (cohPairIso P f).hom.Linear R := fun _ _ _ => rfl

lemma cohPairIso_nat (α : NatX P Q) :
    (cohPairIso Q f).hom.comp ((pair f).cohNat α) =
      (fiber.map (α.app _) (α.app _) (α.naturality _)).comp (cohPairIso P f).hom := rfl

lemma cohPairIso_π :
    (fiber.π _).comp (cohPairIso P f).hom =
      (cohSingleIso P X).hom.comp (pull P (inCone (singleMap f))) := by
  ext; simp

lemma cohPairIso_coneδ (h : i+1=j) (x : ((single Y).coh P).H i) :
    (cohPairIso P f).hom.H j (coneδ P (singleMap f) h x) =
      fiber.δ (P.map f.op) h ((cohSingleIso P Y).hom.H i x) := by
  rw [cohPairIso, Iso.trans_hom, comp_H, AddMonoidHom.comp_apply, cohConeIso_coneδ]
  rw [fiber.mapIso_hom, ← fiber.naturality]

lemma cohPairIso_naturality {X' Y' : C}
    (g : Y' ⟶ X') (a : Y ⟶ Y') (b : X ⟶ X') (w : a ≫ g = f ≫ b) :
    (cohPairIso P f).hom.comp (pull P (pairMap f g a b w)) =
      (fiber.map (P.map b.op) (P.map a.op)
        (by
          change P.map b.op ≫ P.map f.op = P.map g.op ≫ P.map a.op
          simpa using congrArg (fun z => P.map z.op) w.symm)).comp
        (cohPairIso P g).hom := by
  ext <;> simp [val_pull, pair, pairMap, Fintype.sum_sum_type]

lemma cohPairIso_along (α : NatX P (F.op ⋙ S)) :
    (cohPairIso S (F.map f)).hom.comp
        ((pull S (mapPairIso F f).inv).comp ((pair f).cohAlong F α)) =
      (fiber.map (α.app (op X)) (α.app (op Y)) (α.naturality f.op)).comp
        (cohPairIso P f).hom := by
  ext <;> simp [mapPairIso, val_pull, pair, Fintype.sum_sum_type]

end Pair
end Cell
end OAI.NumberTheory.Transcendence
