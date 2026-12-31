module

public import OAI.NumberTheory.Langlands.Swap
import OAI.NumberTheory.Langlands.LMS.Basic

/-! # Four-factor shuffle action -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LMS

variable {C : Ac} [Tensor C] [Rows C] {t : Bool} (G : LMS C t) {A B D E : Row C}

theorem act_four (x : G A) (y : G B) (z : G D) (w : G E) :
    G.act (.four ..) (G.mul (G.mul x y) (G.mul z w)) =
      G.mul (G.mul x z) (G.mul y w) := by
  rw [Row.Iso.four, G.act_trans, G.act_trans, G.act_mulAssoc, G.act_mul, G.act_refl,
    G.act_trans, ← G.act_mulAssoc y, G.act_symm_act, G.act_trans, G.act_mul, G.act_refl,
    G.act_mulComm, G.act_mulAssoc, ← G.act_mulAssoc x, G.act_symm_act]

theorem act_four_symm (x : G A) (y : G B) (z : G D) (w : G E) :
    G.act (Row.Iso.four ..).symm (G.mul (G.mul x z) (G.mul y w)) =
      G.mul (G.mul x y) (G.mul z w) := by
  rw [← G.act_four x y z w, G.act_symm_act]

theorem act_swapLeft (x : G A) (y : G B) (x' : G A) (y' : G B) :
    G.act (.swapLeft A B) (G.mul (G.mul x y) (G.mul x' y')) =
      G.mul (G.mul x' y) (G.mul x y') := by
  rw [Row.Iso.swapLeft, G.act_trans, G.act_four, G.act_trans, G.act_mul, G.act_refl,
    G.act_mulComm, G.act_four_symm]

end OAI.NumberTheory.Langlands.LMS
