module

public import OAI.NumberTheory.Langlands.LatticeModifications.Easel.Pigment
public import OAI.NumberTheory.Langlands.LatticeModifications.Dust.Gear
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum.Oracle

/-!
# From token-word pigments to section books
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Easel

open Supply


namespace Scheme

open scoped Ac
open Vacuum Dust

variable (S : Scheme) (d : Draft)

def scale (r : RateCard) : Scale where
  factor t := r.rate (S.tag d t)
  pos _ := r.pos _

def cell (A : Tokens) : Cell Badge := ⟨S.base d A, S.dust d A⟩

@[simp] lemma base_empty : S.base d ∅ = ∅ := by simp [base]

@[simp] lemma dust_empty : S.dust d ∅ = ∅ := by simp [dust]

variable {N : Ac.{0}} [Tensor N]

def colBook (b : Book N Badge) (r : Book N Badges) : Book N Token :=
  ((b.pull (S.base d) (S.base_empty d)).tensor
    (r.pull (S.dust d) (S.dust_empty d))).copies (S.dust d)

/-- Book of token words, using signed sections of their cells. -/
def book (w : Weave N Badge) : Book N Token where
  v A := w.v (S.cell d A)
  unit := (S.colBook d w.b w.r.book).unit ≫ₐ w.retract (S.cell d ∅)
  mul A B C := w.mult (S.cell d A) (S.cell d B) (S.cell d C)

def gear (w : Weave N Badge) (T : Tray) : Graded N (Token → ℤ) :=
  (S.book d w).grade T.kit.tokens

/-- Ungraded form: plain multiplication agrees literally. -/
structure Writes (T : Tray) (b : Book N Badge) (v : Book N Token) : Prop where
  page {A : Tokens} : A ⊆ T.kit.tokens → A.Plain → v.v A = b.v (S.base d A)
  unit : ArrowEq v.unit b.unit

  mul {A B C : Tokens} : CatWords A B C → C ⊆ T.kit.tokens → C.Plain →
    ArrowEq (v.mul A B C) (b.mul (S.base d A) (S.base d B) (S.base d C))

end Scheme
end OAI.NumberTheory.Langlands.LatticeModifications.Easel
