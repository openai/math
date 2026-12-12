module

public import OAI.NumberTheory.Transcendence.MixedTate.Tri.Cell

/-!
# Yoneda in all degrees

The natural isomorphism expressing cell cohomology as maps
in the homotopy category.
-/

@[expose] public section
noncomputable section

open CategoryTheory Opposite

namespace OAI.NumberTheory.Transcendence.Cell

universe v u
variable {C : Type u} [Category.{v} C] {A B : Cell C} {P Q : Cᵒᵖ ⥤ Cx.{v}}

local notation "Y" => cellY C
local notation "K" => Cx.ho Cᵒᵖ


variable (A)

def hoSlide (T : Cx.Ho.{v} Cᵒᵖ) (i : ℤ) :
    ((Y).obj A ⟶ T⟦i⟧) ≃+ ((Y).obj (A.shift (-i)) ⟶ T) where
  toEquiv := (CategoryTheory.Functor.FullyFaithful.ofFullyFaithful
    (shiftFunctor _ (-i))).homEquiv.trans (Iso.homCongr
      (((Y).commShiftIso (-i)).app A).symm
      ((shiftFunctorCompIsoId _ i (-i) (add_neg_cancel i)).app T))
  map_add' f g := by simp

lemma hoSlide_apply {T : Cx.Ho.{v} Cᵒᵖ} {i : ℤ} (f : (Y).obj A ⟶ T⟦i⟧) :
    A.hoSlide T i f =
      ((Y).commShiftIso (-i)).hom.app A ≫ f⟦-i⟧' ≫
      (shiftFunctorCompIsoId _ i (-i) (add_neg_cancel i)).hom.app T := rfl

variable {A} {i : ℤ} {T U : Cx.Ho.{v} Cᵒᵖ}

lemma hoSlide_pre (f : A ⟶ B) (g : (Y).obj B ⟶ T⟦i⟧) :
    A.hoSlide T i ((Y).map f ≫ g) =
      (Y).map (shiftMap f (-i)) ≫ B.hoSlide T i g := by
  rw [hoSlide_apply, hoSlide_apply, Functor.map_comp, Category.assoc,
    ← Functor.commShiftIso_hom_naturality_assoc]
  rfl

lemma hoSlide_comp (f : (Y).obj A ⟶ T⟦i⟧) (g : T ⟶ U) :
    A.hoSlide U i (f ≫ g⟦i⟧') = A.hoSlide T i f ≫ g := by
  change ((Y).commShiftIso (-i)).hom.app A ≫ (f ≫ g⟦i⟧')⟦-i⟧' ≫
    (shiftFunctorCompIsoId _ i (-i) (add_neg_cancel i)).hom.app U =
    (((Y).commShiftIso (-i)).hom.app A ≫ f⟦-i⟧' ≫
      (shiftFunctorCompIsoId _ i (-i) (add_neg_cancel i)).hom.app T) ≫ g
  simp +instances only [Functor.map_comp, Category.assoc]
  exact congrArg (((Y).commShiftIso (-i)).hom.app A ≫ f⟦-i⟧' ≫ ·)
     ((shiftFunctorCompIsoId _ i (-i) (add_neg_cancel i)).hom.naturality g)

lemma hoSlide_isIso (f : (Y).obj A ⟶ T⟦i⟧) (h : IsIso (A.hoSlide T i f)) :
    IsIso f := by
  change IsIso (((Y).commShiftIso (-i)).hom.app A ≫ f⟦-i⟧' ≫
      (shiftFunctorCompIsoId _ i (-i) (add_neg_cancel i)).hom.app T) at h
  rw [isIso_comp_left_iff, isIso_comp_right_iff] at h
  exact isIso_of_reflects_iso f (shiftFunctor _ (-i))

variable (A P) in
def hoEval (i : ℤ) : ((Y).obj A ⟶ ((K).obj P)⟦i⟧) ≃+ (A.coh P).H i :=
  (A.hoSlide _ i).trans
    (((A.shift (-i)).hoCl P).trans (A.HShift P (neg_add_cancel i)))

lemma hoEval_pre (f : A ⟶ B) (g : (Y).obj B ⟶ ((K).obj P)⟦i⟧) :
    A.hoEval P i ((Y).map f ≫ g) = (pull P f).H i (B.hoEval P i g) := by
  simp only [hoEval, AddEquiv.trans_apply, hoSlide_pre, hoCl_pre, HShift_naturality]

lemma hoEval_comp (f : (Y).obj A ⟶ ((K).obj P)⟦i⟧) (g : P ⟶ Q) :
    A.hoEval Q i (f ≫ ((K).map g)⟦i⟧') = (A.cohTrans g).H i (A.hoEval P i f) := by
  simp only [hoEval, AddEquiv.trans_apply, hoSlide_comp, hoCl_comp, cohTrans, HShift_nat]

lemma hoEval_symm_pre (f : A ⟶ B) (x : (B.coh P).H i) :
    (Y).map f ≫ (B.hoEval P i).symm x =
      (A.hoEval P i).symm ((pull P f).H i x) :=
  (A.hoEval P i).injective (by rw [hoEval_pre]; simp)

lemma hoEval_symm_comp (x : (A.coh P).H i) (g : P ⟶ Q) :
    (A.hoEval P i).symm x ≫ ((K).map g)⟦i⟧' =
      (A.hoEval Q i).symm ((A.cohTrans g).H i x) :=
  (A.hoEval Q i).injective <| by
    have h := A.hoEval_comp (i := i) ((A.hoEval P i).symm x) g
    exact h.trans ((congrArg ((A.cohTrans g).H i) ((A.hoEval P i).apply_symm_apply x)).trans
      ((A.hoEval Q i).apply_symm_apply _).symm)

lemma hoEval_unit (A : Cell C) :
    IsIso ((A.hoEval A.yoneda 0).symm A.yonedaUnit) := by
  let u := (Y).map A.shiftZeroIso.hom
  let f := (A.hoSlide ((K).obj A.yoneda) 0).symm u
  have e : A.hoEval A.yoneda 0 f = A.yonedaUnit := by
    simp only [f, hoEval, AddEquiv.trans_apply, AddEquiv.apply_symm_apply]
    change A.HShift A.yoneda (zero_add 0)
      ((A.shift 0).hoCl A.yoneda ((K).map (yonedaMap A.shiftZeroIso.hom))) = _
    rw [hoCl_map, ← pull_yonedaUnit, HShift_zero]
  rw [← e, AddEquiv.symm_apply_apply]
  apply hoSlide_isIso
  unfold f
  rw [AddEquiv.apply_symm_apply]
  change IsIso ((Y).map A.shiftZeroIso.hom)
  infer_instance

def hoSection (P : Cᵒᵖ ⥤ Cx.{v}) (X : C) (i : ℤ) :
    ((Y).obj (single X) ⟶ ((K).obj P)⟦i⟧) ≃+ (P.obj (op X)).H i :=
  ((single X).hoEval P i).trans (Cx.isoHEquiv (cohSingleIso P X) i)

lemma hoSection_pre {X Z : C} (f : X ⟶ Z)
    (g : (Y).obj (single Z) ⟶ ((K).obj P)⟦i⟧) :
    hoSection P X i ((Y).map (singleMap f) ≫ g) =
      (P.map f.op).H i (hoSection P Z i g) := by
  simp only [hoSection, AddEquiv.trans_apply, hoEval_pre]
  change ((cohSingleIso _ _).hom.H i) ((pull P (singleMap f)).H i _) =
    (P.map f.op).H i (((cohSingleIso _ _).hom.H i) _)
  exact Cx.square_H_apply (cohSingleIso_naturality P f) _

end OAI.NumberTheory.Transcendence.Cell
