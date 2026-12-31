module

public import OAI.NumberTheory.Langlands.Tandem
import OAI.NumberTheory.Langlands.StringDiagramTactic
import OAI.NumberTheory.Langlands.AcBasic
import OAI.NumberTheory.Langlands.AcReassociation

/-!
# Joint packing
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.PackOn

open scoped Ac
variable {S T : Store} {B : ChartBook S} {D : ChartBook T} {C : Ac} [Tensor C]

def loft (X Y U V : C) : IsoA ((X ⊗ₒ Y) ⊗ₒ U ⊗ₒ V) ((X ⊗ₒ U) ⊗ₒ Y ⊗ₒ V) :=
  (tAssoc ..).trans (((IsoA.refl X).tensor ((tAssoc ..).symm.trans
    (((tBraid ..).tensor (.refl _)).trans (tAssoc ..)))).trans (tAssoc ..).symm)

private theorem loft_nat {X Y U V X' Y' U' V' : C}
    (f : Mor X X') (g : Mor Y Y') (a : Mor U U') (b : Mor V V') :
    (f ⊗ₐ g) ⊗ₐ a ⊗ₐ b ≫ₐ (loft ..).hom =
    (loft ..).hom ≫ₐ (f ⊗ₐ a) ⊗ₐ g ⊗ₐ b := by
  unfold loft; strings

private theorem loft_assoc (X Y U V W Z : C) :
    (loft X Y U V).hom ▷ₐ _ ≫ₐ (loft _ _ W Z).hom ≫ₐ
      (tAssoc ..).hom ⊗ₐ (tAssoc ..).hom =
    (tAssoc ..).hom ≫ₐ _ ◁ₐ (loft ..).hom ≫ₐ (loft ..).hom := by
  unfold loft; strings


private theorem loft_braid (X Y U V : C) :
    (tBraid (X ⊗ₒ Y) (U ⊗ₒ V)).hom ≫ₐ (loft ..).hom =
    (loft ..).hom ≫ₐ (tBraid ..).hom ⊗ₐ (tBraid ..).hom := by
  unfold loft; strings

private theorem loft_unit_left (X Y : C) :
    (tLUnit (tUnit C)).inv ▷ₐ _ ≫ₐ (loft _ _ X Y).hom ≫ₐ
      (tLUnit _).hom ⊗ₐ (tLUnit _).hom = (tLUnit _).hom := by
  unfold loft; strings
private theorem loft_unit_right (X Y : C) :
    _ ◁ₐ (tLUnit (tUnit C)).inv ≫ₐ (loft X Y _ _).hom ≫ₐ
      (tRUnit _).hom ⊗ₐ (tRUnit _).hom = (tRUnit _).hom := by
  unfold loft; strings

variable (K : PackOn B C) (L : PackOn D C)

private theorem loft_r {X Y X' Y' : C} (f : Mor X X') (g : Mor Y Y') (U V : C) :
    (f ⊗ₐ g) ▷ₐ _ ≫ₐ (loft _ _ U V).hom =
    (loft ..).hom ≫ₐ f ▷ₐ U ⊗ₐ g ▷ₐ V := by
  rw [← tMap_aid U V, loft_nat]

private theorem loft_l {X Y X' Y' : C} (f : Mor X X') (g : Mor Y Y') (U V : C) :
    _ ◁ₐ (f ⊗ₐ g) ≫ₐ (loft U V _ _).hom =
    (loft ..).hom ≫ₐ U ◁ₐ f ⊗ₐ V ◁ₐ g := by
  rw [← tMap_aid U V, loft_nat]

open ChartBook

def tandem : PackOn (B.tandem D) C where
  bat i := K.bat i.1 ⊗ₒ L.bat i.2
  unit := (tLUnit _).symm.trans (K.unit.tensor L.unit)
  join h := (loft ..).trans
    ((K.join (tandem_split.mp h).1).tensor (L.join (tandem_split.mp h).2))
  ren h := (K.ren (tandem_sends.mp h).1).tensor (L.ren (tandem_sends.mp h).2)
  ren_one i := by simp [IsoA.tensor, K.ren_one, L.ren_one]
  ren_seq h h' := by
    dsimp only [IsoA.tensor]
    rw [tMap_seq_tMap, K.ren_seq, L.ren_seq]
  ren_agree h h' a := congrArg₂ IsoA.tensor
    (K.ren_agree _ _ (Store.tandem_agree.mp a).1)
    (L.ren_agree _ _ (Store.tandem_agree.mp a).2)
  join_ren h hi hj hk := by
    dsimp only [IsoA.trans, IsoA.tensor]
    rw [Mor.seq_assoc, tMap_seq_tMap, raₐ% loft_nat, tMap_seq_tMap,
      K.join_ren _ (tandem_sends.mp hi).1 (tandem_sends.mp hj).1 (tandem_sends.mp hk).1,
      L.join_ren _ (tandem_sends.mp hi).2 (tandem_sends.mp hj).2 (tandem_sends.mp hk).2]
  join_unit_left i := by
    dsimp only [IsoA.trans, IsoA.symm, IsoA.tensor]
    rw [raₐ% wr_seq, raₐ% loft_r, tMap_seq_tMap, K.join_unit_left,
      L.join_unit_left, loft_unit_left]
  join_unit_right i := by
    dsimp only [IsoA.trans, IsoA.symm, IsoA.tensor]
    rw [raₐ% wl_seq, raₐ% loft_l, tMap_seq_tMap, K.join_unit_right,
      L.join_unit_right, loft_unit_right]
  join_assoc h hl h' hr := by
    dsimp only [IsoA.trans, IsoA.tensor]
    rw [raₐ% wr_seq, raₐ% wl_seq, raₐ% loft_r, raₐ% loft_l, tMap_seq_tMap,
      tMap_seq_tMap, K.join_assoc _ _ (tandem_split.mp h').1 (tandem_split.mp hr).1,
      L.join_assoc _ _ (tandem_split.mp h').2 (tandem_split.mp hr).2,
      tMap_seq, raₐ% loft_assoc]
  join_braid h := by
    dsimp only [IsoA.trans, IsoA.tensor]
    rw [raₐ% loft_braid, tMap_seq_tMap, K.join_braid (tandem_split.mp h).1,
      L.join_braid (tandem_split.mp h).2]

end OAI.NumberTheory.Langlands.PackOn
