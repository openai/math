module

public import OAI.NumberTheory.Langlands.LatticeModifications.SealCell.Site.Attach
public import Mathlib.CategoryTheory.Limits.Over
public import Mathlib.CategoryTheory.SmallObject.TransfiniteIteration
import OAI.NumberTheory.Langlands.LatticeModifications.SealCell.Demand.DemandTrans
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Preorder

/-!
# Lifting and attachment for transfinite composition
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.SealCell.Site

open CategoryTheory Limits Category SmallObject

universe u

variable {C : Type u} [Category.{0} C] {T : C} (s : Site T)
variable {J : Type} [LinearOrder J] [OrderBot J] [SuccOrder J] [WellFoundedLT J]

theorem built_iso {K L : C} (k : K ⟶ L) [IsIso k] (t : L ⟶ T) : s.Built k t := by
  intro Y p _ _ _ a h
  exact ⟨p.pull (inv k) a,
    by rw [← p.comp, IsIso.hom_inv_id,p.id],
    by rw [p.w,h,IsIso.inv_hom_id_assoc]⟩

theorem built_transfinite (F : J ⥤ C) [F.IsWellOrderContinuous] (c : Cocone F)
    (hc : IsColimit c) (t : c.pt ⟶ T)
    (h : ∀ j, ¬IsMax j →
      s.Built (F.map (homOfLE (Order.le_succ j))) (c.ι.app _ ≫ t)) :
    s.Built (c.ι.app ⊥) t := by
  intro Y p hp b hb
  exact p.trans_step c b hc (fun j hj => h j hj p hp _ (hb.pre _))

-- Generic over-category iteration.
variable [HasColimitsOfSize.{0,0} C]

theorem built_over (F : J ⥤ Over T) [F.IsWellOrderContinuous] (c : Cocone F)
    (hc : IsColimit c)
    (h : ∀ j, ¬IsMax j → s.Built (F.map (homOfLE (Order.le_succ j))).left
      (F.obj (Order.succ j)).hom) :
    s.Built (c.ι.app ⊥).left c.pt.hom := by
  let : PreservesWellOrderContinuousOfShape J (Over.forget T) := {}
  refine s.built_transfinite (F ⋙ Over.forget T) ((Over.forget T).mapCocone c)
    (isColimitOfPreserves _ hc) c.pt.hom ?_
  intro j hj
  change s.Built (F.map _).left ((c.ι.app _).left ≫ c.pt.hom)
  exact Eq.mpr (congrArg (s.Built _) (Over.w (c.ι.app _))) (h j hj)

def attach (X : Over T) : Over T :=
  Over.mk (s.probe X.hom)

def toAttach (X : Over T) : X ⟶ s.attach X :=
  Over.homMk (s.toThick X.hom) (s.thick_probe X.hom)

variable {s}

omit [HasColimitsOfSize.{0,0} C] in
theorem Built.over_comp {X Y Z : Over T} (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : s.Built f.left Y.hom) (hg : s.Built g.left Z.hom) :
    s.Built (f ≫ g).left Z.hom :=
  Built.comp (by rw [Over.w]; exact hf) hg

omit [HasColimitsOfSize.{0,0} C] in
theorem built_over_iso {X Y : Over T} (i : X ≅ Y) :
    s.Built i.inv.left X.hom := by
  have : IsIso i.inv.left := inferInstanceAs (IsIso ((Over.forget T).map i.inv))
  exact s.built_iso _ _

end OAI.NumberTheory.Langlands.LatticeModifications.SealCell.Site
