module

public import OAI.NumberTheory.Langlands.TFun
public import OAI.NumberTheory.Langlands.WireSys.Emb.Emb
public import OAI.NumberTheory.Langlands.WireOp
public import OAI.NumberTheory.Langlands.LatticeModifications.Atrise.Sealed
import OAI.CategoryTheory.Langlands.TensorInterchange
import OAI.NumberTheory.Langlands.TensorPP.OfCategoryInterchange
import OAI.NumberTheory.Langlands.WireSys.OpBasic

/-!
# Negative rectangles, interchange, and kernels

Elementary calculations used for reading rectangles under Pearl-pair
issuance. We call a join of cylinders in opposite positions a cross;
it's a rectangle with orientation reversed.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay.Issued

open CategoryTheory.Langlands

open scoped Ac
open Atrise

set_option autoImplicit false
set_option backward.isDefEq.lazyProjDelta false

variable {C : Ac.{0}} [Tensor C] (P : WireSys C)
variable {L R X Y : C}

/-- Negative rectangle. -/
abbrev cross (p : P.pred L) (q : P.pred R) :=
  P.ten.cyl R p ⊔ P.ten.lcyl L q

lemma rectangle_negative (p : P.pred L) (q : P.pred R) :
    P.toOp _ (P.ten.rect p q) = cross P.op (P.toOp _ p) (P.toOp _ q) := by
  unfold cross
  erw [← P.toOp_lcyl]
  rfl

lemma emb_cross {Q : WireSys C} (e : P.Emb Q) (p : P.pred L) (q : P.pred R) :
    e (cross P p q) = cross Q (e p) (e q) := by
  rw [cross,cross,e.app_sup,e.app_cyl,e.app_lcyl]


private lemma interchange_left (p : P.pred L) :
    P.map (tInterchange L X R Y).hom (P.ten.cyl _ (P.ten.cyl X p)) =
      P.ten.cyl _ (P.ten.cyl R p) := by
  let i : IsoA (X ⊗ₒ R ⊗ₒ Y) (R ⊗ₒ X ⊗ₒ Y) :=
    (tAssoc ..).symm.trans (((tBraid ..).tensor (.refl _)).trans (tAssoc ..))
  change P.map ((tAssoc ..).hom ≫ₐ _ ◁ₐ i.hom ≫ₐ (tAssoc ..).inv) _ = _
  rw [P.map_seq, P.map_seq, P.ten.cyl_assoc, P.ten.cyl_iso,
    ← P.ten.cyl_assoc, P.map_inv_hom]

private lemma interchange_right (q : P.pred R) :
    P.map (tInterchange L X R Y).hom (P.ten.lcyl _ (P.ten.cyl Y q)) =
      P.ten.cyl _ (P.ten.lcyl L q) := by
  rw [TensorPP.lcyl, ← P.map_seq, ← tInterchange_braid,
    P.map_seq,interchange_left, P.ten.map_cyl]
  rfl

lemma interchange_cross (p : P.pred L) (q : P.pred R) :
    P.map (tInterchange L X R Y).hom
      (cross P (P.ten.cyl X p) (P.ten.cyl Y q)) = P.ten.cyl _ (cross P p q) := by
  rw [cross,cross,P.map_sup,interchange_left,interchange_right,P.ten.cyl_sup]

lemma zip_cross {S W : C}
    (f : Mor (L ⊗ₒ R) S) (g : Mor (X ⊗ₒ Y) W) (iso : g.IsIso)
    (p : P.pred L) (q : P.pred R) :
    P.map (zip f g) (cross P (P.ten.cyl X p) (P.ten.cyl Y q)) =
      P.ten.cyl W (P.map f (cross P p q)) := by
  rw [zip, P.map_seq, interchange_cross]
  exact P.ten.map_cyl f iso.iso _

/-- Kernel of a tensor product. Here we only need the epic case. -/
lemma tensor_kernel (f : Mor L X) (g : Mor R Y)
    (h : P.ten.Interchange) (epic : P.map f ⊤ = ⊤) :
    P.pre (f ⊗ₐ g) ⊥ = cross P (P.pre f ⊥) (P.pre g ⊥) := by
  have e : f ▷ₐ R ≫ₐ X ◁ₐ g = f ⊗ₐ g := by
    rw [tMap_seq_tMap,Mor.seq_aid,Mor.aid_seq]
  have k_eq : P.map (f ▷ₐ R) (P.ten.lcyl L (P.pre g ⊥)) =
      P.pre (X ◁ₐ g) ⊥ := by
    rw [← P.ten.top_rect, h.left, epic, P.ten.top_rect, P.ten.lcyl_pre, P.ten.lcyl_bot]
  rw [← e,P.pre_seq,← k_eq,P.pre_map,cross,P.ten.cyl_pre,P.ten.cyl_bot]

variable {D : Ac.{0}} [Tensor D] [Abel D] [Measured D] [TensorMeasured D]

lemma wire_kernel {A B : D} (F : TFun C D)
    (f : Mor (F L) A) (g : Mor (F R) B) (epic : f.Epic) :
    ((F.mul _ _).inv ≫ₐ f ⊗ₐ g).pull ⊥ =
      cross F.wireSys (f.pull ⊥) (g.pull ⊥) := by
  let Q := WireSys.ofCategory D
  have k_eq : Q.map f ⊤ = ⊤ := (Mor.push_top _).trans epic.range
  change Q.pre (_ ≫ₐ f ⊗ₐ g) _ = cross (Q.pull F) (Q.pre f ⊥) (Q.pre g ⊥)
  rw [Q.pre_seq, tensor_kernel Q f g (TensorPP.ofCategory_interchange D) k_eq,
    ← Q.map_hom, cross,cross,Q.map_sup,Q.pull_cyl,Q.pull_lcyl]

end OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay.Issued
