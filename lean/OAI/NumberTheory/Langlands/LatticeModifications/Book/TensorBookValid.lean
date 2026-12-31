module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bind
public import OAI.NumberTheory.Langlands.LatticeModifications.Book.BookImage
import OAI.CategoryTheory.Langlands.TensorInterchange
import OAI.NumberTheory.Langlands.AcReassociation

/-!
# Validity of pointwise tensor of books
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Book

open CategoryTheory.Langlands

open scoped Ac


variable {N : Ac.{0}} [Tensor N]
  {X Y X' Y' : N}

private theorem interchange_left (f : Mor X X') (g : Mor Y Y') (A B : N) :
    (f ⊗ₐ g) ▷ₐ (A ⊗ₒ B) ≫ₐ (tInterchange ..).hom =
      (tInterchange ..).hom ≫ₐ (f ▷ₐ A) ⊗ₐ (g ▷ₐ B) := by
  simpa only [tMap_aid] using tInterchange_nat f g (aid A) (aid B)

private theorem interchange_right (A B : N) (f : Mor X X') (g : Mor Y Y') :
    (A ⊗ₒ B) ◁ₐ (f ⊗ₐ g) ≫ₐ (tInterchange ..).hom =
      (tInterchange ..).hom ≫ₐ (A ◁ₐ f) ⊗ₐ (B ◁ₐ g) := by
  simpa only [tMap_aid] using tInterchange_nat (aid A) (aid B) f g

variable {α : Type} [DecidableEq α] {b c : Book N α} {W : Finset α}

theorem Valid.tensor (hb : b.Valid W) (hc : c.Valid W) : (b.tensor c).Valid W where
  unit_iso := (tLUnit _).inv_isIso.seq (hb.unit_iso.iso.tensor hc.unit_iso.iso).hom_isIso

  assoc i j k l s := by
    simp only [Book.tensor, wr_seq, wl_seq, Mor.seq_assoc]
    rw [raₐ% interchange_left, raₐ% interchange_right, ← tMap_seq, ← tMap_seq,
      hb.assoc i j k l s, hc.assoc i j k l s, tMap_seq, raₐ% tInterchange_assoc]
  braid i s := by
    simp only [Book.tensor]
    rw [hb.braid i s, hc.braid i s, tMap_seq, raₐ% tInterchange_braid]
  lunit s := by
    simp only [Book.tensor]
    rw [wr_seq, Mor.seq_assoc, raₐ% interchange_left, ← tMap_seq,
      hb.lunit s, hc.lunit s, tInterchange_lUnit, ← Mor.seq_assoc, ← wr_seq]
    simp
  runit s := by
    simp only [Book.tensor]
    rw [wl_seq, Mor.seq_assoc, raₐ% interchange_right, ← tMap_seq,
      hb.runit s, hc.runit s, tInterchange_rUnit, ← Mor.seq_assoc, ← wl_seq]
    simp

theorem Strong.tensor (hb : b.Strong W) (hc : c.Strong W) :
    (b.tensor c).Strong W where
  toValid := hb.toValid.tensor hc.toValid
  mul_iso h s := (tInterchange ..).hom_isIso.seq
    ((hb.mul_iso h s).iso.tensor (hc.mul_iso h s).iso).hom_isIso

end OAI.NumberTheory.Langlands.LatticeModifications.Book
