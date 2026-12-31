module

public import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Button
import OAI.CategoryTheory.Langlands.TensorBiadditivity
import OAI.NumberTheory.Langlands.AbelBipro

/-! # Packing all-left witnesses -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Replay

open CategoryTheory.Langlands

open scoped Ac

variable {D : Ac.{0}} [Tensor D] [Abel D] [Measured D]
variable {X B : D} {K J : Type}


section

variable {Y Z : D} (M : Layout B)
omit [Abel D] [Measured D]

lemma tap_add (l m : M.Λ → Mor X Y) :
    tap M (fun i => l i + m i) = tap M l + tap M m := by
  simp only [tap,add_tMap,Finset.sum_add_distrib]

lemma tap_sum [Fintype K] (l : K → M.Λ → Mor X Y) :
    tap M (fun i => ∑ j, l j i) = ∑ j, tap M (l j) := by
  simp only [tap,sum_tMap]
  rw [Finset.sum_comm]

lemma tap_pre (p : Mor X Y) (l : M.Λ → Mor Y Z) :
    tap M (fun i => p ≫ₐ l i) = p ▷ₐ B ≫ₐ tap M l := by
  simp [tap,Mor.seq_sum,tMap_seq_tMap]

end

namespace Button

variable {M : Layout B} (a : Button X M)
variable {L : D} (p q : Mor L X) (w : (i : a.c.S) → Mor L (a.c.Z i))

def pack (i : M.Λ) : Mor L a.c.Y :=
  (∑ j, chord p q (a.line j) ≫ₐ a.c.inp j i) +
  ∑ j, w j ≫ₐ a.c.aux j i

lemma reads {U} (x : Mor U (L ⊗ₒ B)) :
    (len D).rk (x ≫ₐ tap M (a.pack p q w)) =
      a.c.loss (a.input (x ≫ₐ p ▷ₐ B) (x ≫ₐ q ▷ₐ B)) (fun j => x ≫ₐ w j ▷ₐ B) := by
  have c (b : Bool) : x ≫ₐ chord p q b ▷ₐ B = chord (x ≫ₐ p ▷ₐ B) (x ≫ₐ q ▷ₐ B) b := by
    cases b <;> rfl
  unfold pack
  rw [tap_add,tap_sum M (fun j i => chord p q (a.line j) ≫ₐ a.c.inp j i),
    tap_sum M (fun j i => w j ≫ₐ a.c.aux j i)]
  simp only [tap_pre,Mor.seq_add,Mor.seq_sum,← Mor.seq_assoc,c]
  rfl

end Button
end OAI.NumberTheory.Langlands.LatticeModifications.Replay
