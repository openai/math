module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Plate
public import OAI.CategoryTheory.Langlands.SwapRight

import OAI.NumberTheory.Langlands.LatticeModifications.Supply.GradeValid
import OAI.NumberTheory.Langlands.StringDiagramTactic

/-!
# Splicing two pulses
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Iris

open CategoryTheory.Langlands

open Supply PIT
open scoped Ac

section

variable {N : Ac.{0}} [Tensor N] {X Y K L : N}

/-- Act on factors 1,3. -/
def stitch (f : Mor (X ⊗ₒ K) (Y ⊗ₒ L)) (D : N) :
    Mor ((X ⊗ₒ D) ⊗ₒ K) ((Y ⊗ₒ D) ⊗ₒ L) :=
  (tSwapRight ..).hom ≫ₐ f ▷ₐ D ≫ₐ (tSwapRight ..).hom

variable {A B C H D E : N} (p : Mor D (B ⊗ₒ E)) (q : Mor K (C ⊗ₒ L))

/-- Insert to create Y. -/
def fork (m : Mor (B ⊗ₒ C) Y) : Mor (D ⊗ₒ K) (Y ⊗ₒ E ⊗ₒ L) :=
  p ▷ₐ K ≫ₐ stitch (Insert.one m q) E ≫ₐ (tAssoc ..).hom

private def insert₂ (m : Mor ((A ⊗ₒ B) ⊗ₒ C) H) :=
  Insert.one (aid (A ⊗ₒ B)) p ▷ₐ K ≫ₐ stitch (Insert.one m q) E

private lemma left (l : Mor (A ⊗ₒ B) X) (r : Mor (X ⊗ₒ C) H) :
    Insert.one l p ▷ₐ K ≫ₐ stitch (Insert.one r q) E =
      insert₂ p q (l ▷ₐ C ≫ₐ r) := by
  simp only [insert₂, stitch, Insert.one, tSwapRight_hom]
  strings

private lemma swap (l : Mor (A ⊗ₒ C) Y) (r : Mor (Y ⊗ₒ B) H) :
    insert₂ p q ((tSwapRight ..).hom ≫ₐ l ▷ₐ B ≫ₐ r) =
      stitch (Insert.one l q) D ≫ₐ Insert.one r p ▷ₐ L := by
  simp only [insert₂, stitch, Insert.one, tSwapRight_hom]
  strings

private lemma right (l : Mor (B ⊗ₒ C) Y) (r : Mor (A ⊗ₒ Y) H) :
    insert₂ p q ((tAssoc ..).hom ≫ₐ A ◁ₐ l ≫ₐ r) ≫ₐ (tAssoc ..).hom =
      (tAssoc ..).hom ≫ₐ Insert.one r (fork p q l) := by
  simp only [insert₂, fork, stitch, Insert.one, tSwapRight_hom]
  strings

end

variable {I : Type} {M : Machine I} {i : I}
variable {D E K L : M.N i} {A B C X Y H : Tokens}
variable (p : Mor D (M.V i B ⊗ₒ E)) (q : Mor K (M.V i C ⊗ₒ L))

abbrev act (A X : Tokens) := Insert.one ((M.book i).mul A B X) p

abbrev forkTo (Y : Tokens) := fork p q ((M.book i).mul B C Y)

theorem join_act (a : CatWords A B X) (b : CatWords X C H) (c : CatWords B C Y)
    (d : CatWords A Y H) :
    (act p A X ▷ₐ K ≫ₐ stitch (act q X H) E) ≫ₐ (tAssoc ..).hom =
      (tAssoc ..).hom ≫ₐ act (forkTo p q Y) A H := by
  have v : (M.book i).Valid H := grade_valid (M.R i) H
  rw [act, act, left, v.assoc a b c d le_rfl, right]

theorem cross_act (a : CatWords A B X) (b : CatWords X C H) (c : CatWords A C Y)
    (d : CatWords Y B H) :
    act p A X ▷ₐ K ≫ₐ stitch (act q X H) E =
      stitch (act q A Y) D ≫ₐ act p Y H ▷ₐ L := by
  have e : CatWords B C (B ∪ C) := ⟨b.disj.mono_left a.right, rfl⟩
  have f : CatWords A (B ∪ C) H := ⟨Finset.disjoint_union_right.mpr ⟨a.disj, c.disj⟩,
    by rw [← Finset.union_assoc, a.eq, b.eq]⟩
  have v : (M.book i).Valid H := grade_valid (M.R i) H
  unfold act
  rw [left, ← swap]
  congr 1
  rw [v.assoc a b e f le_rfl, v.assoc c d e.symm f le_rfl, v.braid e f.right]
  rw [wl_seq, Mor.seq_assoc, ← Mor.seq_assoc (tSwapRight ..).hom, tSwapRight_assoc,
    Mor.seq_assoc]

end OAI.NumberTheory.Langlands.LatticeModifications.Iris
