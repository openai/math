module

public import OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve.Pattern
public import OAI.NumberTheory.Langlands.LatticeModifications.Dust.Gear

/-!
# FolioSleeve token book
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve

open Supply

namespace Scheme

open scoped Ac
open Dust

variable (S : Scheme) (d : Draft)

def cell (A : Tokens) : Cell Badge := ⟨S.base d A, S.dust d A⟩

@[simp] lemma base_empty : S.base d ∅ = ∅ := by simp [base]

@[simp] lemma dust_empty : S.dust d ∅ = ∅ := by simp [dust]

variable {N : Ac.{0}} [Tensor N]

def colBook (b : Book N Badge) (r : Book N Badges) : Book N Token :=
  ((b.pull (S.base d) (S.base_empty d)).tensor
    (r.pull (S.dust d) (S.dust_empty d))).copies (S.dust d)

/-- Book of token words, using signed sections of their cells,
as for Tray.weaveBook. -/
def book (w : Weave N Badge) : Book N Token where
  v A := w.v (S.cell d A)
  unit := (S.colBook d w.b w.r.book).unit ≫ₐ w.retract (S.cell d ∅)
  mul A B C := w.mult (S.cell d A) (S.cell d B) (S.cell d C)

def gear (w : Weave N Badge) (T : Tray) : Graded N (Token → ℤ) :=
  (S.book d w).grade T.kit.tokens

end Scheme
end OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve
