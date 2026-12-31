module

public import OAI.NumberTheory.Langlands.LatticeModifications.Slot.Harvest
public import OAI.NumberTheory.Langlands.LatticeModifications.Slot.Swatch
public import OAI.NumberTheory.Langlands.TFun
import OAI.NumberTheory.Langlands.OfCategoryIndependent

/-!
# Unpressing
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Slot


open scoped Ac

variable {N : Ac} [Tensor N]
variable {C : Ac} [Tensor C] [Abel C] [Measured C] [TensorMeasured C]
variable {X Y W : N} (F : TFun N C)

def unpress (x : F.wireSys.pred (X ⊗ₒ Y)) : Sb (F X ⊗ₒ F Y) :=
  (F.mul X Y).inv.push x

lemma unpress_cyl (x : F.wireSys.pred X) :
    unpress F (F.wireSys.ten.cyl Y x) = (Sb.tensor x ⊤) := by
  rw [unpress, F.wireSys_cyl, ← Mor.seq_push, IsoA.hom_inv, Mor.aid_push, Sb.tensor_top]

lemma unpress_lcyl (y : F.wireSys.pred Y) :
    unpress F (F.wireSys.ten.lcyl X y) = (Sb.tensor ⊤ y) := by
  rw [unpress, F.wireSys_lcyl, ← Mor.seq_push, IsoA.hom_inv, Mor.aid_push, Sb.top_tensor]

lemma unpress_inf (x y : F.wireSys.pred (X ⊗ₒ Y)) :
    unpress F (x ⊓ y) = unpress F x ⊓ unpress F y :=
  (F.mul X Y).inv_monic.push_inf x y

lemma unpress_sup (x y : F.wireSys.pred (X ⊗ₒ Y)) :
    unpress F (x ⊔ y) = unpress F x ⊔ unpress F y := Mor.push_sup ..

def rack (x : F.wireSys.pred ((X ⊗ₒ Y) ⊗ₒ W)) : Sb ((F X ⊗ₒ F Y) ⊗ₒ F W) :=
  ((F.mul X Y).inv ▷ₐ F W).push (unpress F x)

lemma rack_cyl (x : F.wireSys.pred (X ⊗ₒ Y)) :
    rack F (F.wireSys.ten.cyl W x) = (unpress F x).tensor ⊤ := by
  rw [rack, unpress_cyl, Sb.push_tensor, Mor.aid_push, unpress]

lemma rack_lcyl (z : F.wireSys.pred W) :
    rack F (F.wireSys.ten.lcyl (X ⊗ₒ Y) z) = Sb.tensor ⊤ z := by
  rw [rack, unpress_lcyl, Sb.push_tensor, Mor.aid_push, Mor.push_top,
    Mor.epic_iff_range.mp (F.mul X Y).inv_epic]

lemma rack_inf (x y : F.wireSys.pred ((X ⊗ₒ Y) ⊗ₒ W)) :
    rack F (x ⊓ y) = rack F x ⊓ rack F y := by
  rw [rack,unpress_inf]
  exact ((tRight (F W)).iso (F.mul X Y)).inv_monic.push_inf ..

lemma rack_sup (x y : F.wireSys.pred ((X ⊗ₒ Y) ⊗ₒ W)) :
    rack F (x ⊔ y) = rack F x ⊔ rack F y := by
  rw [rack,unpress_sup,Mor.push_sup]
  rfl

theorem rack_stitch (lo hi : F.wireSys.pred W) (x : F.wireSys.pred (X ⊗ₒ Y)) :
    rack F (stitch lo hi x) = scrap lo hi (unpress F x) := by
  rw [stitch, strip, grCut, rack_sup,rack_inf,rack_cyl,rack_lcyl,rack_lcyl,
    scrap,Sb.tensor_top,Sb.top_tensor, ← Sb.tensor_eq_inf]

theorem rack_dist_le (x y : F.wireSys.pred ((X ⊗ₒ Y) ⊗ₒ W)) :
    dist (rack F x) (rack F y) ≤ dist x y :=
  (Mor.dist_push_le ..).trans (Mor.dist_push_le ..)

end OAI.NumberTheory.Langlands.LatticeModifications.Slot
