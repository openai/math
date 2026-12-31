module

public import OAI.NumberTheory.Langlands.TensorPP.Triple
import OAI.NumberTheory.Langlands.PP.IsoMore

/-!
# Cylinders on triples: naturality on the first wire
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.TensorPP

open scoped Ac


variable {C : Ac} [Tensor C] {P : PP C} (T : TensorPP P.toRawPP)
    {X X' Y : C}

theorem cyl12_map_wr (Z : C) (f : Mor X X') (p : P.pred (X ⊗ₒ Y)) :
    T.cyl12 Z (P.map (f ▷ₐ Y) p) = P.map (f ▷ₐ (Y ⊗ₒ Z)) (T.cyl12 Z p) := by
  unfold cyl12
  rw [T.cyl_map]
  refine P.map_hom_map _ _ ?_ _
  rw [tAssoc_nat, tMap_aid]

theorem cyl13_map_wr (Z : C) (f : Mor X X') (p : P.pred (X ⊗ₒ Y)) :
    T.cyl13 Z (P.map (f ▷ₐ Y) p) = P.map (f ▷ₐ (Z ⊗ₒ Y)) (T.cyl13 Z p) := by
  unfold cyl13
  rw [T.cyl12_map_wr]
  refine P.map_hom_map ((tLeft X).iso (tBraid Y Z)) ((tLeft X').iso (tBraid Y Z)) ?_ _
  exact (wr_seq_wl _ _).trans (wl_seq_wr _ _).symm

theorem cyl12_pre_wr (Z : C) (f : Mor X X') (p : P.pred (X' ⊗ₒ Y)) :
    T.cyl12 Z (P.pre (f ▷ₐ Y) p) = P.pre (f ▷ₐ (Y ⊗ₒ Z)) (T.cyl12 Z p) := by
  unfold cyl12
  rw [T.cyl_pre]
  refine P.map_hom_pre _ _ ?_ _
  rw [tAssoc_nat, tMap_aid]

theorem cyl13_pre_wr (Z : C) (f : Mor X X') (p : P.pred (X' ⊗ₒ Y)) :
    T.cyl13 Z (P.pre (f ▷ₐ Y) p) = P.pre (f ▷ₐ (Z ⊗ₒ Y)) (T.cyl13 Z p) := by
  unfold cyl13
  rw [T.cyl12_pre_wr]
  refine P.map_hom_pre ((tLeft X).iso (tBraid Y Z)) ((tLeft X').iso (tBraid Y Z)) ?_ _
  exact (wr_seq_wl _ _).trans (wl_seq_wr _ _).symm

end OAI.NumberTheory.Langlands.TensorPP
