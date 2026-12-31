module

public import OAI.NumberTheory.Langlands.STFun.SubFrame

/-!
# Sample tensor frame switch
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open scoped Ac

namespace LayerSwap

variable {W C D : Ac} [Tensor W] [Tensor C] [Tensor D] [Abel C] [Abel D]
    {F : TFun W C} {G : TFun W D} {j : TFun C D}
    (i : TI (F.seq j) G) {X Y : W}

/-- Changing wires along a framed functor. Unpack into the left tape times
the right sample carrier. -/
theorem split (hj : j.Exact) (V : Sb (F (X ⊗ₒ Y))) :
    (G X ◁ₐ (i.app Y).hom).push
      (j.atSub (j.mulFrame (i.app X) (.refl _)) ((F.mul X Y).inv.push V)) =
    (G.mul X Y).inv.push (j.atSub (i.app (X ⊗ₒ Y)) V) := by
  have h : (i.app (X ⊗ₒ Y)).hom ≫ₐ (G.mul X Y).inv =
      ((F.seq j).mul X Y).inv ≫ₐ (i.app X).hom ⊗ₐ (i.app Y).hom := by
    rw [← ((F.seq j).mul X Y).hom_epic.cancel, ← Mor.seq_assoc, i.mul]
    rw [Mor.seq_assoc, IsoA.hom_inv, Mor.seq_aid, IsoA.hom_inv_seq]
  rw [AF.atSub, hj.sub_push, AF.atSub]
  simp only [← Mor.seq_push]
  rw [h, STFun.mulFrame_hom, Mor.seq_assoc, Mor.seq_assoc, tMap_seq_tMap]
  simp
end LayerSwap
end OAI.NumberTheory.Langlands.FundamentalCurve
