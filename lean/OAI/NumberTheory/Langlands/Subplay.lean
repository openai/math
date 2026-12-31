module

public import OAI.NumberTheory.Langlands.DG.Mist
public import OAI.NumberTheory.Langlands.ModuleSlide
public import OAI.NumberTheory.Langlands.ActionA.ModuleRestrict

/-! # Passing a play to smaller actors -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac

variable {A B : Ac.{0}} [Tensor A] [Tensor B]

namespace DG.Play
open _root_.CategoryTheory
attribute [local irreducible] DGCat.instCategoryObj DGCat.instPreadditiveObj

variable {D : DGCat.{0}} (p : Play D A) (r : TFun B A)

def catIso {a b} (i : IsoA a b) : p.obj a ≅ p.obj b :=
  ⟨p.map i.hom,p.map i.inv,by rw [← p.comp,i.hom_inv,p.id],by rw [← p.comp,i.inv_hom,p.id]⟩

def subplay : Play D B where
  obj a := p.obj (r a)
  map f := p.map (r.map f)
  id _ := by rw [AF.map_aid,p.id]
  comp _ _ := by rw [AF.map_seq,p.comp]
  add _ _ := by rw [AF.map_add,p.add]
  unit := p.catIso r.unit.symm ≪≫ p.unit
  assoc _ _ := p.assoc _ _ ≪≫ p.catIso (r.mul _ _)
  natural f g := by
    simp only [Iso.trans_hom,catIso]
    rw [← Category.assoc (preMap ..), ← Category.assoc,p.natural,
      Category.assoc, Category.assoc, ← p.comp, ← p.comp, r.mul_nat]

variable [Stable D]

lemma subplay_bi : (p.action.restrict r).toBiAF.Like (p.subplay r).action.toBiAF :=
  BiAF.Like.refl _

private lemma cast (p q : Play D B) (_ : p.obj = q.obj) (_ : HEq (@p.map) (@q.map)) :
    p.action.toBiAF.Like q.action.toBiAF := by
  cases p; cases q
  rename_i h g
  cases h
  cases g
  exact BiAF.Like.refl _

attribute [local irreducible] post2 DGCat.Obj.post DGCat.Obj.comp atV
lemma subpost_bi (K) : ((p.post K).action.restrict r).toBiAF.Like
    ((p.subplay r).post K).action.toBiAF :=
  ((p.post K).subplay_bi r).trans (cast ((p.post K).subplay r) ((p.subplay r).post K) rfl HEq.rfl)


end DG.Play

lemma ActionA.Slide.sub_slide {C D : Ac} {s : ActionA C A} {t : ActionA D A} {F : AF C D}
    (h : s.Slide t F) (r : TFun B A) :
    (s.restrict r).Slide (t.restrict r) F :=
  h.like.pre (AF.id _) r.toAF

lemma ActionA.Slide.sub_like {C D : Ac} {s : ActionA C A} {t : ActionA D A} {F : AF C D}
    (h : s.Slide t F) (r : TFun B A)
    {u : ActionA C B} {v : ActionA D B}
    (i : (s.restrict r).toBiAF.Like u.toBiAF) (j : (t.restrict r).toBiAF.Like v.toBiAF) :
    u.Slide v F :=
  (((j.pre F (AF.id _)).symm.trans (h.sub_slide r).like).trans (i.post F))

namespace Calibration

variable {C : TriCat.{0}} {s : ActionA C.ac A}

def ActionShift.smaller (h : ActionShift s) (r : TFun B A) : ActionShift (s.restrict r) where
  toTriShift := h.toTriShift
  move := ⟨fun x a => h.move.app x (r a), fun f g => h.move.natural f (r.map g)⟩
  map_full {x y z f g k} a t := by
    change h.full (s.map f (r.map (aid a))) (s.map g (r.map (aid a)))
      (s.map k (r.map (aid a)) ≫ₐ (h.move.app _ (r a)).hom)
    rw [AF.map_aid]
    exact h.map_full (r a) t

lemma Regular.smaller [Abel A] [Measured A] [Abel B] [Measured B]
    (h : Regular s) (r : TFun B A) (hr : ∀ b, len A (r b) = len B b) :
    Regular (s.restrict r) :=
  ⟨h.shift.map (·.smaller r), fun x a b k =>
    h.uniform x _ _ ((hr a).trans (k.trans (hr b).symm))⟩

end Calibration
end OAI.NumberTheory.Langlands
