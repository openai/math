module

public import OAI.NumberTheory.Transcendence.MixedTate.DAK.Raw
public import OAI.NumberTheory.Transcendence.MixedTate.DAK.Bass
public import OAI.NumberTheory.Transcendence.MixedTate.DA.Tate

/-!
# Torus suspension of cells and raw classes

`Slice X n` denotes the shifted cell on one object X. In particular
`U` for Gm shifted [1].

Given a raw K class of A, we get one on U ⊗ A by shifting and
applying bass (over cylinder).
-/

@[expose] public section
noncomputable section

open CategoryTheory MonoidalCategory

namespace OAI.NumberTheory.Transcendence.MixedTate.DAK
open Cell Plus Raw KTheory

section slice

variable {C : Type*} [Category.{0} C]

abbrev Slice (X : C) (n : ℤ) := (single X).shift n

namespace Slice

variable {X Y Z : C}

def map (f : X ⟶ Y) (n) : Slice X n ⟶ Slice Y n :=
  shiftMap (singleMap f) n

@[simp] lemma map_id (X : C) (n) : map (𝟙 X) n = 𝟙 _ := by simp [map]
lemma map_comp (f : X ⟶ Y) (g : Y ⟶ Z) (n) :
    map (f ≫ g) n = map f n ≫ map g n := by simp [map]

lemma spot (f : X ⟶ Y) (n) : (map f n).Spot () () (FreeAbelianGroup.of f) :=
  ⟨⟨by simp [map], by simp⟩, by simp⟩

variable {D : Type*} [Category.{0} D]

def along (F : C ⥤ D) (X) (n) :
    (Slice X n).map F ≅ Slice (F.obj X) n :=
  mapShiftIso (single X) F n ≪≫ shiftIso (mapSingleIso F X) n

lemma along_spot (F : C ⥤ D) (X) (n) :
    (along F X n).hom.Spot () () (FreeAbelianGroup.of (𝟙 _)) :=
  ⟨⟨by simp [along,comp_f], by simp⟩, by simp⟩

end Slice
end slice

namespace Plus

variable {k : Type} [Field k]
variable {X Y : SmFT k} {A B : Cell (SmFT k)}

local notation "Tens" => MonoidalCategory.tensor (SmFT k)

def coordIso (X : SmFT k) (m : ℤ) (A : Cell (SmFT k)) :
    Slice X m ⊗ A ≅ (A.shift m).map (left X) :=
  tensorShiftLeft Tens (single X) A m ≪≫
  shiftIso (tensorSingleLeft Tens X A) m ≪≫
  (A.mapShiftIso (left X) m).symm

lemma coordIso_spot (X : SmFT k) (m : ℤ) (A : Cell (SmFT k)) (i : A.ι) :
    (coordIso X m A).hom.Spot ((),i) i (FreeAbelianGroup.of (𝟙 _)) := by
  have p := (tensorShiftLeft_hom_spot Tens (single X) A m ((),i)).comp
    (((tensorSingleLeft_hom_spot Tens X A i).shift m).comp
      (A.mapShiftIso_inv_spot (left X) m i))
  refine p.congr ?_
  erw [ZArrow.id_comp, ZArrow.id_comp]
  rfl

lemma coordIso_left (f : X ⟶ Y) (m : ℤ) (A : Cell (SmFT k)) :
    Slice.map f m ▷ A ≫ (coordIso Y m A).hom =
      (coordIso X m A).hom ≫ (A.shift m).mapTrans (leftMap f) := by
  ext ⟨⟨⟩,i⟩ j
  refine (((Slice.spot f m).whiskerRight A i).comp (coordIso_spot Y m A i)).compare
    ((coordIso_spot X m A i).comp ((A.shift m).mapTrans_spot (leftMap f) i)) ?_ _
  simp
  rfl

lemma coordIso_right (X : SmFT k) (m : ℤ) (f : A ⟶ B) :
    Slice X m ◁ f ≫ (coordIso X m B).hom =
      (coordIso X m A).hom ≫ mapMap (left X) (shiftMap f m) := by
  ext ⟨⟨⟩,i⟩ j
  rw [(coordIso_spot X m B j).pre, (coordIso_spot X m A i).post]
  simp [whiskerLeft_eq]
  exact tensorZ_sectR Tens X _

end Plus

namespace Raw

variable {C : Type*} [Category.{0} C] {A B : Cell C} {P : Cᵒᵖ ⥤ Cx.{0}}

def preIso (e : A ≅ B) : Raw B P ≃+ Raw A P where
  toFun := pre e.hom
  invFun := pre e.inv
  left_inv x := by rw [← pre_comp,e.inv_hom_id,pre_id]
  right_inv x := by rw [← pre_comp,e.hom_inv_id,pre_id]
  map_add' := map_add _

end Raw

namespace Plus

variable {k : Type} [Field k]
variable {X Y : SmFT k} {A B : Cell (SmFT k)}
variable {P : (SmFT k)ᵒᵖ ⥤ Cx.{0}}

def view (X : SmFT k) (m : ℤ) :
    Raw (Slice X m ⊗ A) P ≃+ Raw (A.shift m) ((left X).op ⋙ P) :=
  (preIso (coordIso X m A)).symm.trans (restrict _)

lemma view_of (X : SmFT k) (m : ℤ) (x : Raw ((A.shift m).map (left X)) P) :
    view X m (pre (coordIso X m A).hom x) = restrict (left X) x := by
  change (restrict _) (pre (coordIso X m A).inv _) = _
  rw [← pre_comp, Iso.inv_hom_id, Raw.pre_id]

lemma view_left (f : X ⟶ Y) (m) (x : Raw (Slice Y m ⊗ A) P) :
    view X m (pre (Slice.map f m ▷ A) x) =
      post (Functor.whiskerRight (NatTrans.op (leftMap f)) P) (view Y m x) := by
  obtain ⟨x,rfl⟩ := (preIso (coordIso Y m A)).surjective x
  change view _ _ (pre _ (pre (coordIso Y m A).hom x)) = post _ (view Y m (pre _ _))
  rw [view_of, ← pre_comp, coordIso_left, pre_comp, view_of, restrict_trans]

lemma view_right (X : SmFT k) (m) (f : A ⟶ B) (x : Raw (Slice X m ⊗ B) P) :
    view X m (pre (Slice X m ◁ f) x) = pre (shiftMap f m) (view X m x) := by
  obtain ⟨x,rfl⟩ := (preIso (coordIso X m B)).surjective x
  change view _ _ (pre _ (pre (coordIso X m B).hom x)) = pre _ (view X m (pre _ _))
  rw [view_of, ← pre_comp, coordIso_right, pre_comp, view_of, restrict_pre]

variable (k)

abbrev U := Slice (G k) 1
abbrev minus : U k ⟶ U k := Slice.map (zero k) 1

variable {k}
variable (M : RingKModel)

def suspend : Raw A (Theory k M) →+ Raw (U k ⊗ A) (Theory k M) :=
  (view (G k) 1).symm.toAddMonoidHom.comp <|
    (post (bass k M)).comp (Raw.shift 1).toAddMonoidHom

lemma view_suspend (x : Raw A (Theory k M)) :
    view (G k) 1 (suspend M x) = post (bass k M) (Raw.shift 1 x) :=
  (view _ _).apply_symm_apply _

lemma suspend_pre (f : A ⟶ B) (x : Raw B (Theory k M)) :
    suspend M (pre f x) = pre (U k ◁ f) (suspend M x) := by
  apply (view _ _).injective
  rw [view_right, view_suspend, view_suspend, shift_pre, pre_post]

lemma view_minus (x : Raw (U k ⊗ A) (Theory k M)) :
    view (G k) 1 (pre (minus k ▷ A) x) = post (reset k M) (view (G k) 1 x) :=
  view_left ..

lemma minus_suspend (x : Raw A (Theory k M)) :
    pre (minus k ▷ A) (suspend M x) = 0 := by
  apply (view _ _).injective
  rw [view_minus, view_suspend, map_zero, ← post_comp, bass_reset, post_zero]

lemma bass_split_raw (h : A.AllAffine) :
    Function.Bijective fun p : Raw (A.shift 1) (Theory k M) × _ =>
      post (constK k M) p.1 + post (bass k M) p.2 :=
  biprod_post _ _ fun i => by
    have := h.shift 1 i
    exact bass_split M _

lemma suspend_inj (h : A.AllAffine) :
    Function.Injective (suspend M (A := A)) := by
  intro x y e
  apply (Raw.shift 1).injective
  have e := congrArg (view (G k) 1) e
  rw [view_suspend, view_suspend] at e
  have z : ((0 : Raw (A.shift 1) (Theory k M)), Raw.shift 1 x) = (0, Raw.shift 1 y) := by
    apply (bass_split_raw M h).injective
    dsimp only
    rw [e]
  exact congrArg Prod.snd z

lemma suspend_range (h : A.AllAffine) (x : Raw (U k ⊗ A) (Theory k M))
    (hx : pre (minus k ▷ A) x = 0) :
    ∃ y, suspend M y = x := by
  obtain ⟨⟨c,y⟩,hy⟩ := (bass_split_raw M h).surjective (view (G k) 1 x)
  dsimp only at hy
  have z := congrArg (post (reset k M)) hy
  rw [← view_minus, hx, map_zero, map_add, ← post_comp, ← post_comp, constK_reset, bass_reset,
    post_zero, add_zero] at z
  exact ⟨(Raw.shift 1).symm y, (view _ _).injective
    (by rw [view_suspend, AddEquiv.apply_symm_apply, ← hy, z, zero_add])⟩

end Plus
end OAI.NumberTheory.Transcendence.MixedTate.DAK
