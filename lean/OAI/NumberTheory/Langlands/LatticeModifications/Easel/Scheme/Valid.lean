module

public import OAI.NumberTheory.Langlands.LatticeModifications.Easel.Scheme.Edge
import OAI.NumberTheory.Langlands.LatticeModifications.Book.TensorBookValid
import OAI.NumberTheory.Langlands.AcReassociation

/-!
# Validity of the pulled-back section book
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Easel

open Supply


namespace Scheme

open Vacuum Dust Finset

variable {S : Scheme} {d : Draft} {T : Tray} {A B C : Tokens} {m : Marker}

open scoped Ac

variable {N : Ac.{0}} [Tensor N] {w : Weave N Badge}

lemma dust_mono (S : Scheme) (d : Draft) : Monotone (S.dust d) :=
  fun _ _ => biUnion_subset_biUnion_of_subset_left _

-- As for Tray.weaveBook (same image argument), here via scheme cells.
set_option backward.isDefEq.respectTransparency.types false in
lemma Legible.valid (p : S.Legible d T) (v : w.Valid T.badges) :
    (S.book d w).Valid T.kit.tokens := by
  have g : (S.colBook d w.b w.r.book).Valid T.kit.tokens := by
    apply Book.Valid.copies _ _ (S.dust_mono d) (S.dust_empty d)
    exact (v.book.pull ⟨p.base,fun h _ => S.base_cat d h⟩).tensor
      (v.rotor.strong.toValid.pull ⟨p.dust,fun h _ => S.dust_cat d h⟩)
  have r : Book.IsHom T.kit.tokens (S.book d w) (S.colBook d w.b w.r.book)
      (fun A => w.inc (S.cell d A)) := by
    constructor
    · have e : S.cell d ∅ = ⟨∅,∅⟩ := by simp [cell]
      have h : w.retract (S.cell d ∅) ≫ₐ w.inc (S.cell d ∅) = aid _ := by
        rw [e]; exact v.plain (empty_subset _)
      simp only [book]
      erw [Mor.seq_assoc, h, Mor.seq_aid]
    · intro A B C c s
      simp only [book, colBook, Book.copies]
      apply bipro.ext_in
      intro i
      rw [Mor.seq_assoc, Mor.seq_assoc, bipro.lift_proj, ← raₐ% tMap_seq]
      exact v.compat (S.join d c) (p.fits s) i
  apply r.valid g
  intro A s X f g e
  have h := congrArg (· ≫ₐ w.retract (S.cell d A)) e
  erw [Mor.seq_assoc, v.split (p.fits s), Mor.seq_assoc, v.split (p.fits s),
    Mor.seq_aid, Mor.seq_aid] at h
  exact h

end Scheme
end OAI.NumberTheory.Langlands.LatticeModifications.Easel
