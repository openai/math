module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Deck.DeckMap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Deg

/-!
# Wall colength and whiskering
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith} {v : R.Place} {E : R.Bundle}

namespace Wall
variable (w : Wall v E)

/-- Extend to a wall with coefficients in B. -/
@[implicit_reducible] def along (B : R.Bundle) : Wall v (E.tensor B) where
  Block := w.Block
  dst r := (w.dst r).tensor B
  row r := Deck.right v (w.row r) (aid _)
  back r := Deck.right v (w.back r) (aid _)
  self r := by rw [← Deck.right_seq, w.self, Mor.aid_seq]; exact Deck.right_aid v
  other h := by rw [← Deck.right_seq, w.other h, Deck.right_zero]

/-- Impose all constraints. -/
def ask (Y : ∀ r, Sb (deck v (w.dst r).obj)) : Sb (deck v E.obj) :=
  Finset.univ.inf fun r => (w.row r).pull (Y r)

private lemma save (v : R.Place) {T U : R.C} (f : Mor T U) (X Y)
    (h : f.push X = ⊤) :
    v.len (X ⊓ f.pull Y).obj = v.len X.obj - (v.len U - v.len Y.obj) := by
  have h₁ := R.deg_push f X
  have h₂ := R.deg_push f (X ⊓ f.pull Y)
  rw [h, R.deg_top] at h₁
  rw [Mor.push_inf_pull, h, top_inf_eq, inf_assoc,
    inf_eq_right.mpr (Mor.ker_le_pull ..)] at h₂
  unfold Place.len
  rw [← sub_div, ← sub_div]
  congr 1
  linarith

theorem len_ask (Y : ∀ r, Sb (deck v (w.dst r).obj)) :
    v.len (w.ask Y).obj = v.len (deck v E.obj) -
      ∑ r, (v.len (deck v (w.dst r).obj) - v.len (Y r).obj) := by
  classical
  unfold ask
  induction Finset.univ (α := w.Block) using Finset.induction_on with
  | empty => simp [Place.len]
  | @insert r s hr ih =>
    rw [Finset.inf_insert, Finset.sum_insert hr, inf_comm, save, ih]
    · ring
    · apply top_unique
      have hk : (w.row r).push ((w.back r).push ⊤) = ⊤ := by
        rw [← Mor.seq_push, w.self, Mor.aid_push]
      rw [← hk]
      apply Mor.push_mono
      refine Finset.le_inf fun r' hr' => Mor.push_le_iff.mp ?_
      rw [← Mor.seq_push, w.other (ne_of_mem_of_not_mem hr' hr).symm, Mor.zero_push]
      exact bot_le

end Wall
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
