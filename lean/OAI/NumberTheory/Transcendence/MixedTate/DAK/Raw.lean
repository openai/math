module

public import OAI.NumberTheory.Transcendence.MixedTate.Tri.Cell
public import OAI.NumberTheory.Transcendence.MixedTate.Cell.Devissage

/-!
# Raw classes on cells

A shorthand for simultaneous occurrences of cell cohomology in degree zero
with varying sites, cells, and coefficients.
-/

@[expose] public section
noncomputable section

open CategoryTheory
open Function (Bijective)

namespace OAI.NumberTheory.Transcendence.MixedTate.DAK
open Cell

variable {C D : Type*} [Category.{0} C] [Category.{0} D]

abbrev Raw (A : Cell C) (P : Cᵒᵖ ⥤ Cx.{0}) := (A.coh P).H 0

namespace Raw

variable {A B L : Cell C} {P Q R : Cᵒᵖ ⥤ Cx.{0}} {T : Dᵒᵖ ⥤ Cx.{0}}

def pre (f : A ⟶ B) : Raw B P →+ Raw A P := (pull P f).H 0

def post (p : P ⟶ Q) : Raw A P →+ Raw A Q := (A.cohTrans p).H 0

lemma pre_comp (f : A ⟶ B) (g : B ⟶ L) (x : Raw L P) :
    pre (f ≫ g) x = pre f (pre g x) := by rw [pre,pull_comp,Cx.comp_H]; rfl

lemma post_comp (p : P ⟶ Q) (q : Q ⟶ R) (x : Raw A P) :
    post (p ≫ q) x = post q (post p x) := by rw [post,cohTrans_comp,Cx.comp_H]; rfl

@[simp] lemma pre_id (x : Raw A P) : pre (𝟙 A) x = x := by rw [pre,pull_id,Cx.id_H]; rfl

@[simp] lemma post_id (x : Raw A P) : post (𝟙 P) x = x := by rw [post,cohTrans_id,Cx.id_H]; rfl

lemma pre_cl (f : A ⟶ B) (g : B.yoneda ⟶ P) :
    pre f (yonedaCl g) = yonedaCl (yonedaMap f ≫ g) := (yonedaCl_pre ..).symm

lemma post_cl (p : P ⟶ Q) (g : A.yoneda ⟶ P) :
    post p (yonedaCl g) = yonedaCl (g ≫ p) := (yonedaCl_comp ..).symm

lemma pre_post (f : A ⟶ B) (p : P ⟶ Q) (x) :
    pre f (post p x) = post p (pre f x) := by
  obtain ⟨y,rfl⟩ := yonedaCl_surjective x
  rw [post_cl, pre_cl, pre_cl, post_cl, Category.assoc]

lemma post_add (p q : P ⟶ Q) (x : Raw A P) :
    post (p+q) x = post p x + post q x := by
  obtain ⟨y,rfl⟩ := yonedaCl_surjective x
  simp [post_cl]

@[simp] lemma post_zero (x : Raw A P) : post (0 : P ⟶ Q) x = 0 := by
  obtain ⟨y,rfl⟩ := yonedaCl_surjective x
  simp [post_cl]

variable {F G : C ⥤ D}

def restrict (F : C ⥤ D) : Raw (A.map F) T ≃+ Raw A (F.op ⋙ T) :=
  Cx.isoHEquiv (A.cohMapIso F T) 0

lemma restrict_cl (F : C ⥤ D) (g : (A.map F).yoneda ⟶ T) :
    restrict F (yonedaCl g) = yonedaCl (A.yonedaAlong F ≫ Functor.whiskerLeft F.op g) :=
  (yonedaCl_along' F g).symm

lemma restrict_pre (F : C ⥤ D) (f : A ⟶ B) (x : Raw (B.map F) T) :
    restrict F (pre (mapMap F f) x) = pre f (restrict F x) :=
  Cx.square_H_apply (cohMapIso_naturality F T f) x

lemma restrict_trans (t : F ⟶ G) (x : Raw (A.map G) T) :
    restrict F (pre (A.mapTrans t) x) =
      post (Functor.whiskerRight (NatTrans.op t) T) (restrict G x) :=
  Cx.square_H_apply (cohMapIso_trans _ t) x

/-- Send classes along a compatible change of arguments. -/
def send (F : C ⥤ D) (p : P ⟶ F.op ⋙ T) : Raw A P →+ Raw (A.map F) T :=
  (restrict F).symm.toAddMonoidHom.comp (post p)

lemma restrict_send (F : C ⥤ D) (p : P ⟶ F.op ⋙ T) (x : Raw A P) :
    restrict F (send F p x) = post p x :=
  (restrict F).apply_symm_apply _

lemma send_pre (F : C ⥤ D) (p : P ⟶ F.op ⋙ T) (f : A ⟶ B) (x) :
    send F p (pre f x) = pre (mapMap F f) (send F p x) := by
  apply (restrict F).injective
  rw [restrict_send, restrict_pre, restrict_send, pre_post]

lemma send_cl (F : C ⥤ D) (p : P ⟶ F.op ⋙ T)
    (f : A.yoneda ⟶ P) (g : (A.map F).yoneda ⟶ T)
    (h : A.yonedaAlong F ≫ Functor.whiskerLeft F.op g = f ≫ p) :
    send F p (yonedaCl f) = yonedaCl g := by
  apply (restrict F).injective
  rw [restrict_send, restrict_cl, h, post_cl]

open Cx (ho shiftF)

def move {K : Type*} [Category* K] [Preadditive K] [HasShift K ℤ]
    {X Y X' Y' : K} (n : ℤ) [(shiftFunctor K n).Additive]
    (α : X' ≅ X⟦n⟧) (β : Y' ≅ Y⟦n⟧) :
    (X ⟶ Y) ≃+ (X' ⟶ Y') where
  toEquiv := ((shiftEquiv K n).fullyFaithfulFunctor.homEquiv).trans
    (Iso.homCongr α.symm β.symm)
  map_add' f g := by
    change α.hom ≫ (shiftFunctor K n).map (f + g) ≫ β.inv =
      α.hom ≫ (shiftFunctor K n).map f ≫ β.inv + α.hom ≫ (shiftFunctor K n).map g ≫ β.inv
    simp

def align (n : ℤ) (Q : Cᵒᵖ ⥤ Cx.{0}) :
    (ho _).obj (shiftF Q n) ≅ ((ho _).obj Q)⟦n⟧ :=
  ((ho _).commShiftIso n).app Q

def rep (A : Cell C) (P : Cᵒᵖ ⥤ Cx.{0}) :
    ((ho _).obj A.yoneda ⟶ (ho _).obj P) ≃+ Raw A P :=
  A.hoCl P

def shift (n : ℤ) : Raw A P ≃+ Raw (A.shift n) (shiftF P n) :=
  (rep _ _).symm.trans <|
    (move n ((ho _).mapIso (A.yonedaShiftIso n) ≪≫ align n A.yoneda)
      (align n P)).trans (rep _ _)

lemma rep_cl (f : A.yoneda ⟶ P) : rep A P ((ho _).map f) = yonedaCl f :=
  hoCl_map f

lemma shift_cl (n : ℤ) (f : A.yoneda ⟶ P) :
    shift n (yonedaCl f) =
      yonedaCl ((A.yonedaShiftIso n).hom ≫ Cx.shiftF.map f n) := by
  rw [← rep_cl f, shift, AddEquiv.trans_apply, AddEquiv.symm_apply_apply, AddEquiv.trans_apply,
    ← rep_cl]
  congr 1
  rw [(ho _).map_comp]
  change ((ho _).map (A.yonedaShiftIso n).hom ≫ (align n A.yoneda).hom) ≫
          (shiftFunctor _ n).map ((ho _).map f) ≫ (align n P).inv = _
  rw [Category.assoc]
  congr 1
  rw [← Category.assoc]
  apply (Iso.comp_inv_eq ..).mpr
  exact ((ho _).commShiftIso_hom_naturality f n).symm

lemma shift_pre (n : ℤ) (f : A ⟶ B) (x : Raw B P) :
    shift n (pre f x) = pre (shiftMap f n) (shift n x) := by
  obtain ⟨g,rfl⟩ := yonedaCl_surjective x
  rw [pre_cl, shift_cl, shift_cl, pre_cl, yonedaShiftIso_naturality_assoc]
  rfl

/-! Pointwise splitting criterion -/

open Limits

private lemma biprod_law {I : Type*} [Category* I] [Preadditive I]
    (H : I → AddCommGrpCat.{0}) (h : ∀ {A B : I}, (A ⟶ B) → H A →+ H B)
    (id : ∀ {A : I} (x), h (𝟙 A) x = x)
    (comp : ∀ {A B C : I} (f : A ⟶ B) (g : B ⟶ C) (x), h (f ≫ g) x = h g (h f x))
    (add : ∀ {A B : I} (f g : A ⟶ B) (x), h (f + g) x = h f x + h g x)
    {A B C : I} [HasBinaryBiproduct A B] (f : A ⟶ C) (g : B ⟶ C) :
    (Bijective fun p : _ × _ => h f p.1 + h g p.2) ↔ Bijective (h (biprod.desc f g)) := by
  have zero {A B : I} (x) : h (0 : A ⟶ B) x = 0 := by
    simpa using add (0 : A ⟶ B) 0 x
  let e : (H A × H B) ≃ H (A ⊞ B) :=
    { toFun p := h biprod.inl p.1 + h biprod.inr p.2
      invFun x := (h biprod.fst x, h biprod.snd x)
      left_inv := by intro; simp [← comp,id,zero]
      right_inv := by
        intro x
        dsimp only
        rw [← comp, ← comp, ← add, biprod.total, id] }
  rw [← e.bijective.of_comp_iff (h _)]
  simp only [e, Equiv.coe_fn_mk, Function.comp_def, map_add, ← comp,
    biprod.inl_desc, biprod.inr_desc]

lemma biprod_post (f : P ⟶ R) (g : Q ⟶ R)
    (h : ∀ i n, Bijective fun p : _ × _ =>
      (f.app (Opposite.op (A.X i))).H n p.1 + (g.app (Opposite.op (A.X i))).H n p.2) :
    Bijective fun p : Raw A P × Raw A Q => post f p.1 + post g p.2 := by
  have : HasBinaryProducts (Cᵒᵖ ⥤ Cx.{0}) :=
    Adjunction.hasLimitsOfShape_of_equivalence (Cx.toCochainF _)
  have : HasBinaryBiproducts (Cᵒᵖ ⥤ Cx.{0}) := HasBinaryBiproducts.of_hasBinaryProducts
  refine (biprod_law (Raw A) post post_id post_comp post_add f g).mpr ?_
  apply A.qiso_cohTrans
  intro i n
  let U := Opposite.op (A.X i)
  refine (biprod_law (fun P : Cᵒᵖ ⥤ Cx.{0} => (P.obj U).H n)
    (fun p => (p.app U).H n) ?_ ?_ ?_ f g).mp (h i n)
  · intros; simp
  · intros; simp
  · intros; simp

end Raw
end OAI.NumberTheory.Transcendence.MixedTate.DAK
