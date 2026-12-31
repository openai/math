module

public import OAI.NumberTheory.Langlands.OC.RealizationBasic
import OAI.NumberTheory.Langlands.OC.Mat.BipMat

/-!
# Comparison with bundle biproducts
-/

public section

noncomputable section

open Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands.OC


open scoped Ac
open ArithmeticIntersections

namespace Data.Good

variable {s : Scale} {R : Arith} {F : LField} {d : Data s R} (h : d.Good F)
variable (A B : Wire s)

private abbrev Z := Wire.leaf (A.space.bip B.space)

def bipComparison (g : A.space.grade = B.space.grade) :
    IsoA (d.atom (A.space.bip B.space)).obj ((d.obj A).bip (d.obj B)).obj where
  hom := bip.lift
    (h.lift (Z A B) A (Mat.budget_fst F g))
    (h.lift (Z A B) B (Mat.budget_snd F g))
  inv := bip.desc
    (h.lift A (Z A B) (Mat.budget_inl F g))
    (h.lift B (Z A B) (Mat.budget_inr F g))
  hom_inv := by
    rw [bip.lift_desc,h.lift_seq,h.lift_seq,h.lift_add]
    exact (h.lift_eq _ _ Mat.bip_sum_id).trans (h.lift_id _)
  inv_hom := by
    change _ = aid (bip (d.obj A).obj (d.obj B).obj)
    apply bip.ext_out <;> apply bip.ext_in <;> simp <;> rw [h.lift_seq]
    · exact (h.lift_eq _ _ Mat.bip_inl_fst).trans (h.lift_id _)
    · exact (h.lift_eq _ _ Mat.bip_inl_snd).trans (h.lift_zero _ _ g)
    · exact (h.lift_eq _ _ Mat.bip_inr_fst).trans (h.lift_zero _ _ g.symm)
    · exact (h.lift_eq _ _ Mat.bip_inr_snd).trans (h.lift_id _)

lemma bipComparison_fst (g : A.space.grade = B.space.grade) :
    (d.atom (A.space.bip B.space)).map (d.obj A) ((h.bipComparison A B g).hom ≫ₐ bip.fst) =
      d.map (F := F) (.leaf (A.space.bip B.space)) A (.fst _ _) := by
  simp only [bipComparison,bip.lift_fst]
  exact h.map_lift (Z A B) A (Mat.budget_fst F g)

lemma bipComparison_snd (g : A.space.grade = B.space.grade) :
    (d.atom (A.space.bip B.space)).map (d.obj B) ((h.bipComparison A B g).hom ≫ₐ bip.snd) =
      d.map (F := F) (.leaf (A.space.bip B.space)) B (.snd _ _) := by
  simp only [bipComparison,bip.lift_snd]
  exact h.map_lift (Z A B) B (Mat.budget_snd F g)

end Data.Good

end OAI.NumberTheory.Langlands.OC
