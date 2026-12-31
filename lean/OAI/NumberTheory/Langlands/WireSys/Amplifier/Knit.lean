module

public import OAI.NumberTheory.Langlands.PackOn.Install
import OAI.NumberTheory.Langlands.StringDiagramTactic
import OAI.NumberTheory.Langlands.TensorPP.PPBasic
import OAI.NumberTheory.Langlands.PP.CutsBasic

/-!
# Knitting

Given two disjoint charts, one can merge cuts on the product of
battery-decorated wires into the product of wires. Merge cylinders =
cylinders of closed cuts; this is coordinatization, not independence
or interchange.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.WireSys.Amplifier
open scoped Ac

variable {N : Ac} [Tensor N] {P Q : WireSys N} {S : Store} {B : ChartBook S}
    {K : PackOn B N} (A : P.Amplifier K Q) {i j k : B.Chart} (h : B.Split i j k)
    {X X' Y : N}

private def foldIso (K : PackOn B N) (h : B.Split i j k) (X Y : N) :
    IsoA ((K.bat i ⊗ₒ X) ⊗ₒ K.bat j ⊗ₒ Y) (K.bat k ⊗ₒ X ⊗ₒ Y) :=
  (tAssoc ..).symm.trans (((tRight Y).iso
    ((tBraid ..).trans (K.prepend h.symm X))).trans (tAssoc ..))

private theorem fold_hom :
    (foldIso K h X Y).hom = (tAssoc ..).inv ≫ₐ
      ((tBraid ..).hom ≫ₐ (K.prepend h.symm X).hom) ▷ₐ Y ≫ₐ (tAssoc ..).hom := rfl

public section
def knit (h : B.Split i j k)
    (p : P.pred ((K.bat i ⊗ₒ X) ⊗ₒ K.bat j ⊗ₒ Y)) : Q.pred (X ⊗ₒ Y) :=
  A.close k (P.map (foldIso K h ..).hom p)

theorem knit_cyl (p : P.pred (K.bat i ⊗ₒ X)) (Y) :
    A.knit h (P.ten.cyl (K.bat j ⊗ₒ Y) p) = Q.ten.cyl Y (A.close i p) := by
  rw [knit, ← A.close_install h.symm p, ← A.close_cyl12, ← P.ten.cyl_assoc,
      PackOn.install, TensorPP.lcyl, TensorPP.cyl12, ← P.toPP.map_seq]
  simp only [← P.toPP.map_seq, TensorPP.cyl_map, fold_hom]
  congr 2
  strings

variable (p : P.pred ((K.bat i ⊗ₒ X) ⊗ₒ K.bat j ⊗ₒ Y))

theorem knit_braid :
    A.knit h.symm (P.map (tBraid ..).hom p) = Q.map (tBraid ..).hom (A.knit h p) := by
  rw [knit, knit, ← close_map]
  simp only [← P.toPP.map_seq, fold_hom, PackOn.prepend_hom]
  rw [← K.join_braid h.symm]
  congr 2
  strings

theorem knit_lcyl (X) (r : P.pred (K.bat j ⊗ₒ Y)) :
    A.knit h (P.ten.lcyl (K.bat i ⊗ₒ X) r) = Q.ten.lcyl X (A.close j r) := by
  exact (A.knit_braid h.symm _).trans (congrArg _ (A.knit_cyl ..))

theorem knit_inf (p' : P.pred ((K.bat i ⊗ₒ X) ⊗ₒ K.bat j ⊗ₒ Y)) :
    A.knit h (p ⊓ p') = A.knit h p ⊓ A.knit h p' := by
  rw [knit, knit, knit, P.toPP.map_hom, P.toPP.map_hom, P.toPP.map_hom,
    P.toPP.pre_inf, close_inf]

theorem knit_mono : Monotone (A.knit h (X := X) (Y := Y)) :=
  fun _ _ l => inf_eq_left.mp ((A.knit_inf ..).symm.trans (congrArg _ (inf_eq_left.mpr l)))

theorem knit_map (f : Mor X X') :
    A.knit h (P.map ((K.bat i ◁ₐ f) ▷ₐ _) p) =
      Q.map (f ▷ₐ _) (A.knit h p) := by
  rw [knit, knit, ← close_map]
  simp only [← P.toPP.map_seq, fold_hom, PackOn.prepend_hom]
  congr 2
  strings

private theorem fold_inv :
    (foldIso K h X Y).inv = ((tAssoc ..).inv ≫ₐ
      ((K.prepend h.symm X).inv ≫ₐ (tBraid ..).inv) ▷ₐ Y) ≫ₐ (tAssoc ..).hom := rfl

theorem knit_pre (f : Mor X' X) :
    A.knit h (P.pre ((K.bat i ◁ₐ f) ▷ₐ _) p) =
      Q.pre (f ▷ₐ _) (A.knit h p) := by
  rw [knit, knit, ← close_pre, P.toPP.map_hom, P.toPP.map_hom,
    ← P.toPP.pre_seq, ← P.toPP.pre_seq]
  congr 2
  simp only [fold_inv, PackOn.prepend_inv]
  strings

end
end OAI.NumberTheory.Langlands.WireSys.Amplifier
