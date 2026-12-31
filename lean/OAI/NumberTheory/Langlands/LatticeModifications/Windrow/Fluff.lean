module
public import OAI.NumberTheory.Langlands.LatticeModifications.Windrow.Cross
public import OAI.NumberTheory.Langlands.LatticeModifications.Windrow.Dross

/-! # Vertex evaluation of swap equations -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Windrow
open DG _root_.CategoryTheory
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {A : Ac.{0}} [Tensor A]
    {C D : DGCat.{0}} [Stable C] [Stable D]
    (s : Play C A) (t : Play D A) (i : Enh C D)

attribute [local irreducible] DGCat.instCategoryObj DGCat.instPreadditiveObj

structure Fluff where
  swap (a) : (t.obj a).comp i ≅ i.comp (s.obj a)

namespace Fluff

variable {s t i} (p : Fluff s t i)

local notation "F" => acFunctor i.h

set_option backward.isDefEq.respectTransparency.types false in
def dross : Dross s.action t.action F where
  app x a := acIso (isoV (p.swap a) x)
  nat := by
    intro x y u a
    rw [Play.right_arrow, Play.right_arrow]
    have e := @atV_nat _ _ _ _ (p.swap a).hom x y u
    rw [DGCat.Obj.comp_h_map,DGCat.Obj.comp_h_map] at e
    exact e

omit [Stable C] [Stable D] in
lemma atV_eqTo {f g : Enh C D} (h : f = g) (x : C.Obj) :
    atV (eqToHom h) x = eqToHom (by rw [h]) := by
  subst g; exact atV_id ..

set_option backward.isDefEq.respectTransparency.types false in
lemma spectator (x) {a b} (f : Mor a b) :
    t.action.map (aid _) f ≫ₐ (p.dross.app x b).hom =
      (p.dross.app x a).hom ≫ₐ (F).map (s.action.map (aid _) f) ↔
    atV (preMap i (t.map f) ≫ (p.swap b).hom) x =
      atV ((p.swap a).hom ≫ postMap i (s.map f)) x := by
  rewrite [Play.left_arrow,Play.left_arrow,atV_comp,atV_comp,atV_preMap,atV_postMap]
  rfl

set_option backward.isDefEq.respectTransparency.types false in
lemma unit (x) :
    (p.dross.app x _).hom ≫ₐ (F).map (s.action.unit x).hom = (t.action.unit _).hom ↔
    atV ((p.swap _).hom ≫ postMap i s.unit.hom) x =
      atV (preMap i t.unit.hom ≫ eqToHom (by rw [DGCat.Obj.eta_comp,DGCat.Obj.comp_eta])) x := by
  rewrite [atV_comp,atV_comp,atV_postMap,atV_preMap,atV_eqTo]
  dsimp only [DGCat.Obj.comp_ob,show C.eta.ob x = x from rfl,
    show ∀ y, D.eta.ob y = y from fun _ => rfl]
  simp only [eqToHom_refl,Category.comp_id]
  rfl

set_option backward.isDefEq.respectTransparency.types false in
lemma assoc (x a b) :
    t.action.map (p.dross.app x a).hom (aid b) ≫ₐ (p.dross.app _ _).hom ≫ₐ
        (F).map (s.action.assoc x a b).hom =
      (t.action.assoc _ _ _).hom ≫ₐ (p.dross.app _ _).hom ↔
    atV (eqToHom (DGCat.Obj.comp_assoc ..) ≫ postMap (t.obj b) (p.swap a).hom ≫
        eqToHom (DGCat.Obj.comp_assoc ..).symm ≫ preMap (s.obj a) (p.swap b).hom ≫
        eqToHom (DGCat.Obj.comp_assoc ..) ≫ postMap i (s.assoc a b).hom) x =
      atV (preMap i (t.assoc a b).hom ≫ (p.swap _).hom) x := by
  rewrite [Play.right_arrow]
  simp only [atV_comp,atV_preMap,atV_postMap,atV_eqTo]
  dsimp only [DGCat.Obj.comp_ob]
  simp only [eqToHom_refl,Category.id_comp]
  rfl

end Fluff

def Cross.fluff (z : Cross s t i) : Fluff s t i :=
  ⟨z.swap⟩

lemma Cross.laws (z : Cross s t i) (x) : (z.fluff s t i).dross.Laws x where
  spectator f := ((z.fluff s t i).spectator _ _).mpr (congrArg (fun f => atV f x) (z.natural f))
  unit := ((z.fluff s t i).unit _).mpr (congrArg (fun f => atV f x) z.unit)
  assoc a b := ((z.fluff s t i).assoc _ _ _).mpr (congrArg (fun f => atV f x) (z.assoc a b))

end OAI.NumberTheory.Langlands.LatticeModifications.Windrow
