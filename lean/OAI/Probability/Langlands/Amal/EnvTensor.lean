module

public import OAI.Probability.Langlands.Amal.Test
import OAI.NumberTheory.Langlands.AcBasic
import OAI.CategoryTheory.Langlands.SwapRight
import OAI.NumberTheory.Langlands.TensorIsomorphisms

/-!
# Tensor of environments
-/

@[expose] public section

noncomputable section

namespace OAI.Probability.Langlands.Amal

open CategoryTheory.Langlands NumberTheory.Langlands

open scoped Ac

variable {A B : Ac.{0}} {E D : Type} [Monoid E] [Monoid D]

namespace Env

@[instance_reducible] def idle (E : Type) [Monoid E] (X : A) : Env E A where
  obj := X
  act _ := aid X
  one := rfl
  mul _ _ := (Mor.aid_seq _).symm

@[simp] theorem act_idle (X : A) (e : E) : (idle E X).act e = aid X := rfl

variable {T U V W : Env E A}

def Like (T U : Env E A) : Prop :=
  ∃ i : IsoA T.obj U.obj, T.Inter U i.hom

@[refl] theorem Like.refl (T : Env E A) : T.Like T :=
  ⟨.refl _, fun _ => by simp⟩

@[symm] theorem Like.symm (h : T.Like U) : U.Like T := by
  obtain ⟨i,hi⟩ := h
  refine ⟨i.symm,fun e => ?_⟩
  change _ ≫ₐ i.inv = i.inv ≫ₐ _
  apply i.hom_isIso.cancel_right.mp
  rw [Mor.seq_assoc,Mor.seq_assoc,hi,← Mor.seq_assoc i.inv,i.inv_hom,Mor.aid_seq,Mor.seq_aid]

theorem Like.trans (h : T.Like U) (g : U.Like V) : T.Like V := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨j,hj⟩ := g
  exact ⟨i.trans j, fun e => by rw [IsoA.trans_hom, ← Mor.seq_assoc, hi, Mor.seq_assoc, hj,
    Mor.seq_assoc]⟩

theorem Like.pull (h : T.Like U) (p : D →* E) : (T.pull p).Like (U.pull p) := by
  obtain ⟨i,hi⟩ := h
  exact ⟨i,fun _ => hi _⟩

theorem Like.thru (h : T.Like U) (F : AF A B) : (T.thru F).Like (U.thru F) := by
  obtain ⟨i,hi⟩ := h
  refine ⟨F.iso i,fun e => ?_⟩
  change F.map _ ≫ₐ F.map _ = F.map _ ≫ₐ F.map _
  rw [← F.map_seq, ← F.map_seq, hi]

variable [Tensor A]

@[instance_reducible] def tensor (T U : Env E A) : Env E A where
  obj := T.obj ⊗ₒ U.obj
  act e := T.act e ⊗ₐ U.act e
  one := by simp
  mul := by simp [mul, tMap_seq_tMap]

@[simp] theorem obj_tensor (T U : Env E A) : (T.tensor U).obj = T.obj ⊗ₒ U.obj := rfl

@[simp] theorem act_tensor (T U : Env E A) (e) :
    (T.tensor U).act e = T.act e ⊗ₐ U.act e := rfl

theorem Like.tensor (h : T.Like U) (g : V.Like W) : (T.tensor V).Like (U.tensor W) := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨j,hj⟩ := g
  exact ⟨i.tensor j, fun e => by simp [tMap_seq_tMap, hi e, hj e]⟩

theorem like_braid (T U : Env E A) : (T.tensor U).Like (U.tensor T) :=
  ⟨_,fun _ => tBraid_nat ..⟩


theorem like_assoc (T U V : Env E A) :
    ((T.tensor U).tensor V).Like (T.tensor (U.tensor V)) :=
  ⟨_,fun _ => tAssoc_nat ..⟩

theorem like_lunit (T : Env E A) : ((idle E (tUnit A)).tensor T).Like T :=
  ⟨_,fun _ => tLUnit_nat _⟩

theorem like_thru [Tensor B] (j : TFun A B) (T U : Env E A) :
    ((T.thru j.toAF).tensor (U.thru j.toAF)).Like ((T.tensor U).thru j.toAF) :=
  ⟨_,fun _ => j.mul_nat ..⟩

@[simp] theorem mass_tensor [Abel A] [Measured A] [TensorMeasured A] (T U : Env E A) :
    (T.tensor U).mass = T.mass * U.mass :=
  len_tObj ..

theorem Like.rk [Abel A] [Measured A] {W : World A} {T U : Env E W.B} (h : T.Like U)
    {X Y : A} (f : Arr E X Y) : T.rk W f = U.rk W f := by
  obtain ⟨i,hi⟩ := h
  exact T.rk_inter W i hi f

open Alg

/-- Absorb one environment into the coefficients. -/
@[instance_reducible] def foldAF (U : Env E A) (p : E →* D) : AF (Alg E A) (Alg D A) :=
  Alg.functor (fun X => Alg.obj D (U.obj ⊗ₒ X)) (fun e a => atom (p e) (U.act e ⊗ₐ a))
    (by simp [tMap_add, atom_add]) (by simp [aid_eq]) (by simp [mul, tMap_seq_tMap])

variable {X Y : A} (U : Env E A) (p : E →* D)

def fold (f : Arr E X Y) : Arr D (U.obj ⊗ₒ X) (U.obj ⊗ₒ Y) := (U.foldAF p).map f

@[simp] theorem fold_atom (e) (a : Mor X Y) :
    U.fold p (atom e a) = atom (p e) (U.act e ⊗ₐ a) := by
  unfold fold foldAF; rw [functor_atom]

@[simp] theorem fold_add (f g : Arr E X Y) : U.fold p (f+g) = U.fold p f + U.fold p g :=
  (U.foldAF p).map_add f g

theorem eval_fold [Tensor B] (j : TFun A B) (T : Env D B) (f : Arr E X Y) :
    ((T.pull p).tensor (U.thru j.toAF)).eval j f ≫ₐ (T.move j _ _).hom =
      (T.move j _ _).hom ≫ₐ T.eval j (U.fold p f) := by
  induction f using Alg.ind with
  | add => simp [*, Mor.add_seq, Mor.seq_add]
  | atom e a =>
    simp only [fold_atom, eval_atom, act_tensor, act_pull, act_thru]
    exact ((ActionA.regular B).restrict j).assoc_nat _ _ _

theorem rk_fold [Abel A] [Measured A] (W : World A) (T : Env D W.B) (f : Arr E X Y) :
    T.rk W (U.fold p f) = ((T.pull p).tensor (U.thru W.j.toAF)).rk W f :=
  (rk_iso _ _ (U.eval_fold p W.j T f)).symm

end Env

variable [Tensor A]

@[no_expose] def shuttle (X Y Z W : A) :
    IsoA ((X ⊗ₒ Y) ⊗ₒ (Z ⊗ₒ W)) ((X ⊗ₒ Z) ⊗ₒ (Y ⊗ₒ W)) :=
  (tAssoc ..).symm.trans (((tSwapRight X Y Z).tensor (.refl W)).trans (tAssoc ..))

theorem shuttle_nat {X Y Z W X' Y' Z' W' : A}
    (a : Mor X X') (b : Mor Y Y') (c : Mor Z Z') (d : Mor W W') :
    (a ⊗ₐ b) ⊗ₐ (c ⊗ₐ d) ≫ₐ (shuttle ..).hom =
      (shuttle ..).hom ≫ₐ (a ⊗ₐ c) ⊗ₐ (b ⊗ₐ d) := by
  apply (tAssoc ..).hom_isIso.cancel_left.mp
  simp only [shuttle, IsoA.trans_hom, IsoA.tensor_hom, IsoA.refl_hom, IsoA.symm_hom,
    Mor.seq_assoc]
  rw [← raₐ% tAssoc_nat, ← tAssoc_nat]
  simp
  rw [← Mor.seq_assoc, tMap_seq_tMap, ← Mor.seq_assoc _ _ (tAssoc ..).hom,
    tMap_seq_tMap, tSwapRight_nat, Mor.aid_seq, Mor.seq_aid]

end OAI.Probability.Langlands.Amal
