module

public import OAI.NumberTheory.Transcendence.MixedTate.Cell.Vanish
public import OAI.NumberTheory.Transcendence.Geo.Cx.Cart
public import OAI.NumberTheory.Transcendence.Geo.Cx.ConeF
import OAI.NumberTheory.Transcendence.MixedTate.Cell.Full

/-!
# Cell cohomology and changes of coefficients

* Short exact sequences
* Objectwise fibers
* Vertexwise criteria: quasi-isomorphisms, including a range
* Vertexwise cartesian squares
-/

@[expose] public section
noncomputable section

open CategoryTheory Opposite

namespace OAI.NumberTheory.Transcendence

universe u v u' v'
variable {C : Type*} [Category* C]

namespace Cell
open Cx

variable (A : Cell C)
    {P : Cᵒᵖ ⥤ Cx.{u}} {Q : Cᵒᵖ ⥤ Cx.{v}} {R : Cᵒᵖ ⥤ Cx.{u'}}
    (f : NatX P Q) (g : NatX Q R) {n : ℤ}

lemma inj_cohNat
    (h : ∀ i, Function.Injective ((f.app (op (A.X i))).f (n - A.deg i))) :
    Function.Injective ((A.cohNat f).f n) := by
  intro x y e
  apply (A.cohEEquiv P n).injective
  funext i
  exact h i (congrArg (fun z => (A.cohEEquiv Q n z) i) e)

lemma range_cohNat (y : (A.coh Q).E n) :
    y ∈ Set.range ((A.cohNat f).f n) ↔
      ∀ i, A.cohEEquiv Q n y i ∈ Set.range ((f.app (op (A.X i))).f _) := by
  constructor
  · rintro ⟨x,rfl⟩
    exact fun i => ⟨A.cohEEquiv P n x i, rfl⟩
  intro h
  choose z hz using h
  obtain ⟨x, rfl⟩ := (A.cohEEquiv P n).surjective z
  exact ⟨x, (A.cohEEquiv Q n).injective (funext hz)⟩

lemma surj_cohNat
    (h : ∀ i, Function.Surjective ((f.app (op (A.X i))).f (n - A.deg i))) :
    Function.Surjective ((A.cohNat f).f n) :=
  fun _ => (A.range_cohNat ..).mpr fun i => h i _

lemma exact_cohNat
    (h : ∀ i, Function.Exact ((f.app (op (A.X i))).f (n - A.deg i)) ((g.app _).f _)) :
    Function.Exact ((A.cohNat f).f n) ((A.cohNat g).f n) := by
  intro y
  rw [range_cohNat, ← (A.cohEEquiv R n).map_eq_zero_iff, funext_iff]
  exact forall_congr' fun i => h i _

variable {f g}

lemma shortExact_cohNat
    (h : ∀ i, ShortExact (f.app (op (A.X i))) (g.app _)) :
    ShortExact (A.cohNat f) (A.cohNat g) where
  inj _ := A.inj_cohNat _ fun i => (h i).inj _
  exact _ := A.exact_cohNat _ _ fun i => (h i).exact _
  surj _ := A.surj_cohNat _ fun i => (h i).surj _

end Cell

namespace Cx.NatX

variable {P : C ⥤ Cx.{u}} {Q : C ⥤ Cx.{v}}
    {P' : C ⥤ Cx.{u'}} {Q' : C ⥤ Cx.{v'}}

/-- `Cx.fiberF` with two universe levels. -/
-- Defeq to `fiberX` (Deligne/MV).
@[implicit_reducible] def fiberPs (f : NatX P Q) : C ⥤ Cx where
  obj X := fiber (f.app X)
  map k := fiber.map (P.map k) (Q.map k) (f.naturality k).symm
  map_id _ := by ext <;> simp
  map_comp _ _ := by ext <;> simp

@[simp] lemma fiberPs_obj (f : NatX P Q) (X) : f.fiberPs.obj X = fiber (f.app X) := rfl
@[simp] lemma fiberPs_map (f : NatX P Q) {X Y} (k : X ⟶ Y) :
    f.fiberPs.map k = fiber.map (P.map k) (Q.map k) (f.naturality k).symm := rfl

lemma fiberPs_ofNatTrans {Q : C ⥤ Cx.{u}} (f : P ⟶ Q) :
    (ofNatTrans f).fiberPs = fiberF f := rfl

@[simps app] def fiberπ (f : NatX P Q) : NatX f.fiberPs P where
  app X := fiber.π (f.app X)
  naturality _ := rfl

@[simps app] def fiberMap {f : NatX P Q} {g : NatX P' Q'}
    (a : NatX P P') (b : NatX Q Q') (h : g.comp a = b.comp f) :
    NatX f.fiberPs g.fiberPs where
  app X := fiber.map (a.app X) (b.app X) (congrArg (·.app X) h)
  naturality k := by
    ext i x
    exact fiber.ext (a.naturality_apply k (fiber.fst x)) (b.naturality_apply k (fiber.snd x))

end Cx.NatX

namespace Cell
open Cx ZArrow
variable (A : Cell C)
    {P : Cᵒᵖ ⥤ Cx.{u}} {Q : Cᵒᵖ ⥤ Cx.{v}}
    (f : NatX P Q) {n : ℤ}

/-! ### Comparison with fiber of cell cochains -/

@[simp] lemma fiberPs_fst_act {X Y : C} (a : X ⟶ℤ Y) (x : (fiber (f.app (op Y))).E n) :
    fiber.fst ((act f.fiberPs a).f n x) = (act P a).f n (fiber.fst x) := by
  induction a using FreeAbelianGroup.induction_on <;> simp_all

@[simp] lemma fiberPs_snd_act {X Y : C} (a : X ⟶ℤ Y) (x : (fiber (f.app (op Y))).E n) :
    fiber.snd ((act f.fiberPs a).f n x) = (act Q a).f _ (fiber.snd x) := by
  induction a using FreeAbelianGroup.induction_on <;> simp_all

def toFiberCell (n : ℤ) :
    (fiber (A.cohNat f)).E n →+ (A.coh f.fiberPs).E n where
  toFun x := ⟨fun i q =>
    fiber.mk ((fiber.fst x).val i q)
      (sign (A.deg i) • (fiber.snd x).val i (q-1)), by
      intro i q h
      apply fiber.ext <;>
        simp [(fiber.fst x).supp _ _ h, (fiber.snd x).supp i (q-1) (by omega)]⟩
  map_zero' := by ext; apply fiber.ext <;> simp
  map_add' := by intros; ext; apply fiber.ext <;> simp [smul_add]

@[simp] lemma val_toFiberCell (x : (fiber (A.cohNat f)).E n) (i q) :
    (A.toFiberCell f n x).val i q = fiber.mk ((fiber.fst x).val i q)
      (sign (A.deg i) • (fiber.snd x).val i (q-1)) := rfl

def cohFiberInv : fiber (A.cohNat f) ⟶ₖ A.coh f.fiberPs where
  f := A.toFiberCell f
  comm {m n} h x := by
    ext i q
    apply fiber.ext <;> simp [val_d, smul_sub, smul_add, Finset.smul_sum]
    · refine Finset.sum_congr rfl fun j _ => ?_
      exact fiberPs_fst_act ..
    · rw [sub_add_eq_sub_sub_swap, sub_eq_add_neg _ (∑ _, _), add_comm _ (-_), ← Finset.sum_neg_distrib]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw (transparency := .instances) [fiberPs_snd_act]
      by_cases e : A.deg i = A.deg j + 1
      · simp [e]
      · simp [A.d_deg _ _ e]

def ofFiberCell (x : (A.coh f.fiberPs).E n) : (fiber (A.cohNat f)).E n :=
  fiber.mk ⟨fun i q => fiber.fst (x.val i q), by intros; rw [x.supp _ _ ‹_›]; simp⟩
    ⟨fun i q => (Q.obj _).reindex (add_sub_cancel_right q 1)
      (sign (A.deg i) • fiber.snd (x.val i (q+1))),
      by intro i q _; rw [x.supp _ _ (by omega)]; simp⟩

lemma ofFiberCell_snd (x : (A.coh f.fiberPs).E n) (i q) :
    (fiber.snd (A.ofFiberCell f x)).val i (q-1) =
      sign (A.deg i) • fiber.snd (x.val i q) := by
  have H {a b : ℤ} (e : a-1=b) :
      (fiber.snd (A.ofFiberCell f x)).val i b =
      (Q.obj _).reindex e (sign (A.deg i) • fiber.snd (x.val i a)) := by
    obtain rfl : a=b+1 := by omega
    rfl
  rw [H rfl, reindex_refl]

lemma toFiberCell_bijective (n : ℤ) : Function.Bijective (A.toFiberCell f n) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨A.ofFiberCell f, fun x => ?_, fun x => ?_⟩
  · ext i q
    · rfl
    · obtain ⟨q,rfl⟩ : ∃ p, q=p-1 := ⟨q+1, by omega⟩
      rw [ofFiberCell_snd, val_toFiberCell, fiber.snd_mk, sign_smul_sign_smul]
  · ext i q
    apply fiber.ext
    · rfl
    · rw [val_toFiberCell, fiber.snd_mk, ofFiberCell_snd, sign_smul_sign_smul]

def cohFiberIso : A.coh f.fiberPs ≅ fiber (A.cohNat f) :=
  ((A.cohFiberInv f).toIso (A.toFiberCell_bijective f)).symm

@[simp] lemma val_cohFiberIso_inv (x : (fiber (A.cohNat f)).E n) (i q) :
    ((A.cohFiberIso f).inv.f n x).val i q = fiber.mk ((fiber.fst x).val i q)
      (sign (A.deg i) • (fiber.snd x).val i (q-1)) := rfl

@[simp] lemma fst_cohFiberIso (x : (A.coh f.fiberPs).E n) (i q) :
    (fiber.fst ((A.cohFiberIso f).hom.f n x)).val i q = fiber.fst (x.val i q) := by
  conv_rhs => rw [← iso_hom_inv_apply (A.cohFiberIso f) x]
  rfl

@[simp] lemma snd_cohFiberIso (x : (A.coh f.fiberPs).E n) (i q) :
    (fiber.snd ((A.cohFiberIso f).hom.f n x)).val i (q-1) =
      sign (A.deg i) • fiber.snd (x.val i q) := by
  conv_rhs => rw [← iso_hom_inv_apply (A.cohFiberIso f) x]
  rw [val_cohFiberIso_inv, fiber.snd_mk, sign_smul_sign_smul]

lemma cohFiberIso_π :
    (fiber.π _).comp (A.cohFiberIso f).hom = A.cohNat f.fiberπ := by
  ext; exact fst_cohFiberIso ..

section
variable {P' : Cᵒᵖ ⥤ Cx.{u'}} {Q' : Cᵒᵖ ⥤ Cx.{v'}}
    {f} {g : NatX P' Q'} {a : NatX P P'} {b : NatX Q Q'}

lemma cohNat_square (h : g.comp a = b.comp f) :
    (A.cohNat g).comp (A.cohNat a) = (A.cohNat b).comp (A.cohNat f) := by
  rw [← cohNat_comp, ← cohNat_comp, h]

lemma cohFiberIso_nat (h : g.comp a = b.comp f) :
    (fiber.map _ _ (A.cohNat_square h)).comp (A.cohFiberIso f).hom =
      (A.cohFiberIso g).hom.comp (A.cohNat (NatX.fiberMap _ _ h)) := by
  ext n x i q
  · simp
    exact (fiber.fst_map (a.app (op (A.X i))) (b.app (op (A.X i))) _ (x.val i q)).symm
  · obtain ⟨q,rfl⟩ : ∃ p, q=p-1 := ⟨q+1, by omega⟩
    simp
    exact congrArg (sign (A.deg i) • ·)
      (fiber.snd_map (a.app (op (A.X i))) (b.app (op (A.X i))) _ (x.val i q)).symm

end

variable {A} {B : Cell C}

lemma cohFiberIso_naturality (k : A ⟶ B) :
    (fiber.map _ _ (cohNat_naturality f k).symm).comp (B.cohFiberIso f).hom =
      (A.cohFiberIso f).hom.comp (pull f.fiberPs k) := by
  ext n x i q
  · simp [val_pull]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact (fiberPs_fst_act ..).symm
  · obtain ⟨q,rfl⟩ : ∃ p, q=p-1 := ⟨q+1, by omega⟩
    simp [val_pull, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw (transparency := .instances) [fiberPs_snd_act]
    obtain h|h := eq_or_ne (A.deg i) (B.deg j)
    · rw [h]
    · simp [k.f_deg _ _ h]

/-! ### Vertexwise quasi-isomorphisms -/

end Cell
namespace Cx

lemma fiber.vanish_iff_surj_inj {X : Cx} {Y : Cx} (f : X ⟶ₖ Y) {m n : ℤ} (h : m+1=n) :
    Subsingleton ((fiber f).H n) ↔
      Function.Surjective (f.H m) ∧ Function.Injective (f.H n) :=
  let l := fiber.les f
  ⟨fun s => ⟨surj_of_exact_zero (l.right h) s, inj_of_exact_zero (l.mid _) s⟩,
   fun p => zero_of_exact_surj_inj (l.right h) (l.left h) (l.mid _) p.1 p.2⟩

end Cx

namespace Cell
open Cx

variable (A : Cell C) {P : Cᵒᵖ ⥤ Cx.{u}} {Q : Cᵒᵖ ⥤ Cx.{v}}
    {f : NatX P Q}

/-- Sharp diagonal criterion: surjective on one diagonal, injective on
the next, imply the analogous statement for cell cohomology. -/
lemma surj_inj_cohNat_H {m n : ℤ} (e : m+1=n)
    (h : ∀ i, Function.Surjective ((f.app (op (A.X i))).H (m - A.deg i)) ∧
      Function.Injective ((f.app (op (A.X i))).H (n - A.deg i))) :
    Function.Surjective ((A.cohNat f).H m) ∧ Function.Injective ((A.cohNat f).H n) := by
  rw [← fiber.vanish_iff_surj_inj _ e]
  have z : Subsingleton ((A.coh f.fiberPs).H n) :=
    A.vanish fun i =>
      (fiber.vanish_iff_surj_inj _ (by omega)).mpr (h i)
  exact (iso_qiso (A.cohFiberIso f) n).2.subsingleton

lemma bijective_cohNat_H (n : ℤ)
    (hs : ∀ i, Function.Surjective ((f.app (op (A.X i))).H (n-1 - A.deg i)))
    (hb : ∀ i, Function.Bijective ((f.app (op (A.X i))).H (n - A.deg i)))
    (hi : ∀ i, Function.Injective ((f.app (op (A.X i))).H (n+1 - A.deg i))) :
    Function.Bijective ((A.cohNat f).H n) :=
  ⟨(A.surj_inj_cohNat_H (sub_add_cancel n 1) (fun i => ⟨hs i, (hb i).1⟩)).2,
   (A.surj_inj_cohNat_H rfl (fun i => ⟨(hb i).2, hi i⟩)).1⟩

lemma qiso_cohNat (h : ∀ i, (f.app (op (A.X i))).Qiso) : (A.cohNat f).Qiso :=
  fun n => A.bijective_cohNat_H n
    (fun i => (h i _).2) (fun i => h i _) (fun i => (h i _).1)

lemma qiso_cohTrans {Q : Cᵒᵖ ⥤ Cx.{u}} {f : P ⟶ Q}
    (h : ∀ i, (f.app (op (A.X i))).Qiso) : (A.cohTrans f).Qiso :=
  A.qiso_cohNat (f := .ofNatTrans f) h

section along
variable {D : Type*} [Category* D] (F : C ⥤ D)
    {S : Dᵒᵖ ⥤ Cx.{v}} {a : NatX P (F.op ⋙ S)}

lemma surj_inj_cohAlong_H {m n : ℤ} (e : m+1=n)
    (h : ∀ i, Function.Surjective ((a.app (op (A.X i))).H (m - A.deg i)) ∧
      Function.Injective ((a.app (op (A.X i))).H (n - A.deg i))) :
    Function.Surjective ((A.cohAlong F a).H m) ∧ Function.Injective ((A.cohAlong F a).H n) := by
  obtain ⟨hs,hi⟩ := A.surj_inj_cohNat_H e h
  rw [cohAlong_eq, Cx.Hom.comp_H, Cx.Hom.comp_H]
  exact ⟨(iso_qiso (A.cohMapIso F S).symm m).2.comp hs,
    (iso_qiso (A.cohMapIso F S).symm n).1.comp hi⟩

lemma qiso_cohAlong (h : ∀ i, (a.app (op (A.X i))).Qiso) : (A.cohAlong F a).Qiso := by
  rw [cohAlong_eq]
  exact (iso_qiso (A.cohMapIso F S).symm).comp (A.qiso_cohNat h)

end along

/-! ### Cartesian squares -/

variable {P' : Cᵒᵖ ⥤ Cx.{u'}} {Q' : Cᵒᵖ ⥤ Cx.{v'}}
    {g : NatX P' Q'} {a : NatX P P'} {b : NatX Q Q'}

lemma isCart_cohNat_global
    (h : ∀ X, IsCart (f.app X) (a.app X) (b.app X) (g.app X)) :
    IsCart (A.cohNat f) (A.cohNat a) (A.cohNat b) (A.cohNat g) := by
  have w : g.comp a = b.comp f := NatX.ext fun X => (h X).comm.symm
  exact ⟨(A.cohNat_square w).symm,
    (qiso_iff_square (A.cohFiberIso_nat w) (iso_qiso _) (iso_qiso _)).mp
      (A.qiso_cohNat fun _ => (h _).qiso)⟩

section
variable {D : Type*} [Category* D] (F : D ⥤ C)
    (B : Cell D) (e : B.map F ≅ A)

private def viaMapIso (P : Cᵒᵖ ⥤ Cx) :
    A.coh P ≅ B.coh (F.op ⋙ P) :=
  pullIso P e ≪≫ B.cohMapIso F P

private lemma viaMapIso_nat (f : NatX P Q) :
    (viaMapIso A F B e Q).hom.comp (A.cohNat f) =
      (B.cohNat (f.whisker F.op)).comp (viaMapIso A F B e P).hom := by
  unfold viaMapIso
  rw [Iso.trans_hom, Iso.trans_hom, pullIso_hom, pullIso_hom, comp_eq, comp_eq,
    Cx.Hom.comp_assoc, cohNat_naturality, ← Cx.Hom.comp_assoc, cohMapIso_nat, Cx.Hom.comp_assoc]

end

lemma isCart_cohNat
    (h : ∀ i, IsCart (f.app (op (A.X i))) (a.app _) (b.app _) (g.app _)) :
    IsCart (A.cohNat f) (A.cohNat a) (A.cohNat b) (A.cohNat g) := by
  let F := inducedFunctor A.X
  obtain ⟨B, ⟨e⟩⟩ := A.essImage_mapFunctor F fun i => ⟨i, ⟨Iso.refl _⟩⟩
  have k : IsCart (B.cohNat (f.whisker F.op)) (B.cohNat (a.whisker F.op))
      (B.cohNat (b.whisker F.op)) (B.cohNat (g.whisker F.op)) :=
    B.isCart_cohNat_global fun X => h X.unop
  refine (isCart_iff_of_cube _ _ _ _
    (viaMapIso_nat A F B e f) (viaMapIso_nat A F B e a)
    (viaMapIso_nat A F B e b) (viaMapIso_nat A F B e g) ?_ k.comm
    (iso_qiso _) (iso_qiso _) (iso_qiso _) (iso_qiso _)).mpr k
  rw [← cohNat_comp, ← cohNat_comp]
  exact A.cohNat_congr fun i => (h i).comm

end Cell
end OAI.NumberTheory.Transcendence
