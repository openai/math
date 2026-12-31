module

public import OAI.NumberTheory.Langlands.AcBasic

/-!
# Restrict an isomorphism to direct summands
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.IsoA

open scoped Ac
variable {C : Ac} {X Y A B : C} (e : IsoA X Y)
variable {i : Mor A X} {p : Mor X A} {j : Mor B Y} {q : Mor Y B}

/-- Restrict an isomorphism to direct summands. -/
def retractIso
    (h : i ≫ₐ p = aid _) (k : j ≫ₐ q = aid _)
    (comm : (p ≫ₐ i) ≫ₐ e.hom = e.hom ≫ₐ q ≫ₐ j) :
    IsoA A B where
  hom := i ≫ₐ e.hom ≫ₐ q
  inv := j ≫ₐ e.inv ≫ₐ p
  hom_inv := by
    simp only [Mor.seq_assoc]
    rw [← Mor.seq_assoc q, ← Mor.seq_assoc e.hom, ← comm]
    simp only [Mor.seq_assoc]
    rw [← Mor.seq_assoc e.hom, e.hom_inv, Mor.aid_seq, h, Mor.seq_aid, h]
  inv_hom := by
    simp only [Mor.seq_assoc]
    rw [← Mor.seq_assoc p, ← Mor.seq_assoc (p ≫ₐ i), comm]
    simp only [Mor.seq_assoc]
    rw [← Mor.seq_assoc e.inv, e.inv_hom, Mor.aid_seq, k, Mor.seq_aid, k]

end OAI.NumberTheory.Langlands.IsoA
