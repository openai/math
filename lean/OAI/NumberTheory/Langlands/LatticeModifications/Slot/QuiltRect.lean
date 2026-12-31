module

public import OAI.NumberTheory.Langlands.LatticeModifications.Slot.Promising.Crop
public import OAI.NumberTheory.Langlands.LatticeModifications.Slot.Unpress

/-!
# Quilting yields rectangular approximation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Slot


open Pair

open scoped Ac

variable {N : Ac} [Tensor N]
variable {C : Ac} [Tensor C] [Abel C] [Measured C] [TensorMeasured C]
variable {X Y W : N} (F : TFun N C)

private theorem pure_rect {A B : C} (x : Sb A) (y : Sb B) : Rect (x.tensor y) := by
  have r := Rect.push x.incl y.incl Rect.top
  rwa [← Sb.top_tensor_top,Sb.push_tensor,Mor.push_top,Mor.push_top,
    x.range_incl,y.range_incl] at r

theorem Swatch.rect_unpress {x : F.wireSys.pred (X ⊗ₒ Y)} (h : Swatch x) :
    Rect (unpress F x) := by
  induction h with
  | cyl => rw [unpress_cyl]; exact pure_rect ..
  | lcyl => rw [unpress_lcyl]; exact pure_rect ..
  | inf _ _ i j => rw [unpress_inf]; exact .inf i j
  | sup _ _ i j => rw [unpress_sup]; exact .sup i j

theorem Patch.rect_rack {x : F.wireSys.pred ((X ⊗ₒ Y) ⊗ₒ W)} (h : Patch x) :
    Rect ((tAssoc (F X) (F Y) (F W)).hom.push (rack F x)) := by
  induction h with
  | cyl h =>
    rw [rack_cyl,Sb.tensor_top]
    exact (h.rect_unpress F).padR _
  | lcyl =>
    rw [rack_lcyl,← Sb.top_tensor_top,Sb.assoc_push_tensor]
    exact pure_rect ..
  | inf _ _ i j =>
    rw [rack_inf,(tAssoc ..).hom_monic.push_inf]
    exact .inf i j
  | sup _ _ i j =>
    rw [rack_sup,Mor.push_sup]
    exact .sup i j

theorem Coverlet.promising {x : F.wireSys.pred (X ⊗ₒ Y)} {ε} (h : Coverlet x ε) :
    Promising (unpress F x) ε := by
  obtain ⟨W,a,b,le,pos,p,hp,err⟩ := h
  refine ⟨F W,a,b,le,pos,_,hp.rect_rack F,?_⟩
  rw [← rack_stitch, ← Sb.dist_eq]
  refine (Mor.dist_push_le ..).trans ((rack_dist_le F ..).trans ?_)
  exact (dist_comm ..).le.trans err

theorem Quilted.rectApprox [AllLengths C]
    {x : F.wireSys.pred (X ⊗ₒ Y)} (h : Quilted x) :
    RectApprox ((F.mul X Y).hom.pull x) 0 := by
  rw [IsoA.pull_eq_push]
  intro ε he
  exact ((h (ε/2) (half_pos he)).promising F).crop ε (half_lt_self he)

end OAI.NumberTheory.Langlands.LatticeModifications.Slot
