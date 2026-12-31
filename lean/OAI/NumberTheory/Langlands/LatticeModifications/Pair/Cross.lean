module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Program
import OAI.NumberTheory.Langlands.TensorIsomorphisms
import OAI.NumberTheory.Langlands.AcBasic
import OAI.NumberTheory.Langlands.AcReassociation

/-!
# Crossing spectator wires
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

open scoped Ac

variable {S : Ac} [Tensor S] {X Y Z X' Y' Z' : S}

theorem cross_hom (X Y Z : S) :
    (cross X Y Z).hom =
      (tAssoc _ _ _).inv ≫ₐ (tBraid X Y).hom ▷ₐ Z ≫ₐ (tAssoc _ _ _).hom := rfl

theorem cross_inv (X Y Z : S) :
    (cross X Y Z).inv = (cross Y X Z).hom := by
  simp [cross, tBraid_inv]

theorem cross_cross (X Y Z : S) :
    (cross X Y Z).hom ≫ₐ (cross Y X Z).hom = aid _ := by
  rw [← cross_inv X Y, IsoA.hom_inv]

theorem cross_nat (f : Mor X X') (g : Mor Y Y') (h : Mor Z Z') :
    f ⊗ₐ g ⊗ₐ h ≫ₐ (cross X' Y' Z').hom =
      (cross X Y Z).hom ≫ₐ g ⊗ₐ f ⊗ₐ h := by
  rw [cross_hom, ← Mor.seq_assoc, tAssoc_inv_nat, Mor.seq_assoc, ← Mor.seq_assoc ((f ⊗ₐ g) ⊗ₐ h),
    tMap_seq_tMap, tBraid_nat, Mor.seq_aid]
  rw [cross_hom, Mor.seq_assoc, Mor.seq_assoc, ← tAssoc_nat,
    ← Mor.seq_assoc ((tBraid _ _).hom ▷ₐ _), tMap_seq_tMap, Mor.aid_seq]

lemma assoc_wr (f : Mor X X') (Y Z : S) :
    (f ▷ₐ Y) ▷ₐ Z ≫ₐ (tAssoc _ _ _).hom =
      (tAssoc _ _ _).hom ≫ₐ f ▷ₐ (Y ⊗ₒ Z) := by
  rw [tAssoc_nat, tMap_aid]

lemma assoc_wl (X Y : S) (f : Mor Z Z') :
    (X ⊗ₒ Y) ◁ₐ f ≫ₐ (tAssoc _ _ _).hom =
      (tAssoc _ _ _).hom ≫ₐ X ◁ₐ Y ◁ₐ f := by
  simpa only [tMap_aid] using tAssoc_nat (aid X) (aid Y) f

lemma cross_braid (X Y Z : S) :
    (cross X Y Z).hom ≫ₐ Y ◁ₐ (tBraid X Z).hom =
      (tBraid X (Y ⊗ₒ Z)).hom ≫ₐ (tAssoc Y Z X).hom := by
  rw [cross_hom, Mor.seq_assoc, Mor.seq_assoc, ← tHexagon, IsoA.inv_hom_seq]

theorem cross_block (X Y Z W : S) :
    (cross X (Y ⊗ₒ Z) W).hom ≫ₐ (tAssoc _ _ _).hom =
      X ◁ₐ (tAssoc Y Z W).hom ≫ₐ (cross _ _ _).hom ≫ₐ Y ◁ₐ (cross _ _ _).hom := by
  have hi := (tLeft Y).map_isIso ((tLeft Z).map_isIso (tBraid X W).hom_isIso)
  change (Y ◁ₐ Z ◁ₐ (tBraid X W).hom).IsIso at hi
  apply hi.cancel_right.mp
  simp only [Mor.seq_assoc]
  rw [← assoc_wl, raₐ% cross_braid, ← wl_seq, cross_braid, wl_seq, raₐ% cross_braid,
    raₐ% tBraid_nat, tPentagon]

theorem block_cross (X Y Z W : S) :
    (cross (Y ⊗ₒ Z) X W).hom ≫ₐ X ◁ₐ (tAssoc Y Z W).hom =
      (tAssoc _ _ _).hom ≫ₐ Y ◁ₐ (cross _ _ _).hom ≫ₐ (cross _ _ _).hom := by
  apply (cross X (Y ⊗ₒ Z) W).hom_isIso.cancel_left.mp
  rw [← Mor.seq_assoc, cross_cross, Mor.aid_seq, raₐ% cross_block,
    ← Mor.seq_assoc (Y ◁ₐ (cross _ _ _).hom), ← wl_seq, cross_cross,
    tMap_aid, Mor.aid_seq, cross_cross, Mor.seq_aid]

end OAI.NumberTheory.Langlands.LatticeModifications.Pair
