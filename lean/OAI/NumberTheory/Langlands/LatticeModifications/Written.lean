module

public import OAI.NumberTheory.Langlands.Settlement
public import OAI.NumberTheory.Langlands.LatticeModifications.SupplyGrade

/-!
# Literal presentation on ordinary pages
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Supply

open scoped Ac

variable {N : Ac.{0}} [Tensor N]

/-- A graded record contains a book on the ordinary pages. -/
structure Written (T : Tray) (b : Book N Badge) (r : Graded N (Token → ℤ)) : Prop where
  page {A : Tokens} : A ⊆ T.kit.tokens → A.Plain → r.v (deg A) = b.v A.pay
  unit : ArrowEq r.unit.hom b.unit
  mul {A B C : Tokens} (c : CatWords A B C) : C ⊆ T.kit.tokens → C.Plain →
    ArrowEq (r.mul c.add) (b.mul A.pay B.pay C.pay)

namespace Written
variable {T T' : Tray} {b : Book N Badge} {r : Graded N (Token → ℤ)} (h : Written T b r)
include h

lemma book_mul {A B C : Tokens} (c : CatWords A B C) (s : C ⊆ T.kit.tokens) (p : C.Plain) :
    ArrowEq (r.book.mul A B C) (b.mul A.pay B.pay C.pay) := by
  simp only [Graded.book,dite_eq_left c.add]
  exact h.mul c s p

lemma book_unit : ArrowEq r.book.unit b.unit := by
  simp only [Graded.book]
  exact (castArrow_arrowEq rfl (congrArg r.v deg_empty.symm) _).trans h.unit

lemma restrict (s : T'.kit.tokens ⊆ T.kit.tokens) : Written T' b r :=
  ⟨fun a => h.page (a.trans s),h.unit,fun c a => h.mul c (a.trans s)⟩

lemma sync (s : T.Sync T') : Written T' b r := h.restrict s.tokens.ge

end Written
end OAI.NumberTheory.Langlands.LatticeModifications.Supply

namespace OAI.NumberTheory.Langlands.LatticeModifications
open Supply

lemma CatWords.pay {A B C : Tokens} (c : CatWords A B C) : CatWords A.pay B.pay C.pay := by
  obtain ⟨h,rfl⟩ := c
  exact ⟨Tokens.pay_disjoint h,Tokens.pay_union.symm⟩

end OAI.NumberTheory.Langlands.LatticeModifications
