module

public import OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve.Scheme.Tradition
public import OAI.NumberTheory.Langlands.LatticeModifications.Written
import OAI.NumberTheory.Langlands.LatticeModifications.WriteFlat
import OAI.NumberTheory.Langlands.LatticeModifications.Book.TensorBookValid

/-!
# Plain pages
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve

open Supply

namespace Scheme

open Dust Finset

variable {S : Scheme} {d : Draft} {T : Tray} {A B C : Tokens}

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

namespace Legible

variable (p : S.Legible d T) (v : w.Valid T.badges) (f : w.Flat T.badges)
include p v f

lemma mul_plain (j : CatWords A B C) (s : C ⊆ T.kit.tokens) (q : C.Plain) :
    ArrowEq ((S.book d w).mul A B C) (w.b.mul A.pay B.pay C.pay) := by
  change ArrowEq (w.mult ..) _
  rw [cell_plain _ _ q,cell_plain _ _ (q.mono j.left),cell_plain _ _ (q.mono j.right)]
  exact WriteFlat.mult v f j.pay (base_plain S d q ▸ p.base s)

omit v in
lemma page_plain (s : A ⊆ T.kit.tokens) (q : A.Plain) :
    (S.book d w).v A = w.b.v A.pay := by
  change w.v _ = _
  rw [cell_plain _ _ q]
  exact (f _ (base_plain S d q ▸ p.base s) (Bits.top ∅)).src

lemma written : Written T w.b (S.gear d w T) := by
  have g := (Book.grade_spec (p.valid v)).2
  refine ⟨fun s q => (g.obj s).trans (p.page_plain f s q), ?_, ?_⟩
  · let R := S.gear d w T
    have cast : ArrowEq R.book.unit R.unit.hom := by
      simp only [Graded.book]
      exact castArrow_arrowEq rfl (congrArg R.v deg_empty.symm) _
    have j : CatWords (∅ : Tokens) ∅ ∅ := by constructor <;> simp
    have e := p.mul_plain v f j (empty_subset _) (by simp [Tokens.Plain])
    rw [Tokens.pay_empty] at e
    exact cast.symm.trans (g.unit.trans (WriteFlat.unit_unique' e
      ((p.valid v).lunit (empty_subset _)) (v.book.runit (empty_subset _))))
  · intro _ _ _ j s q
    have e := g.mul j s
    simp only [Graded.book,dite_eq_left j.add] at e
    exact e.trans (p.mul_plain v f j s q)

end Legible
end Scheme
end OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve
