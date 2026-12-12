module

public import OAI.NumberTheory.Transcendence.Arc.Defs

/-! # Counting sheets -/

public section

namespace OAI.NumberTheory.Transcendence.Arc

open Matrix

lemma card_sheet_le (ι : Type) [DecidableEq ι] [Fintype ι] (n : ℕ) [NeZero n] :
    Fintype.card (Sheet ι n) ≤ n ^ (Fintype.card ι * Fintype.card ι) := by
  calc
    _ ≤ Fintype.card (Matrix ι ι (ZMod n)) :=
      Fintype.card_le_of_injective Units.val Units.val_injective
    _ = _ := by rw [Fintype.card_congr Matrix.of.symm, Fintype.card_fun, Fintype.card_fun, ZMod.card, pow_mul]

end OAI.NumberTheory.Transcendence.Arc
