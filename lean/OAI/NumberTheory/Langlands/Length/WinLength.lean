module

public import OAI.NumberTheory.Langlands.Bundle
public import OAI.NumberTheory.Langlands.AbelLength
import OAI.NumberTheory.Langlands.Length.BLLength

/-!
# Lengths of windows

Linearity of the length of windows of a formal bundle.
-/

public section

namespace OAI.NumberTheory.Langlands.Length

variable {C : Ac} [Abel C] [Tau C]

theorem win_eq (ℓ : Length C ℝ) (B : FB C) (d : ℝ) :
    ℓ (win d B) = max d 0 * ℓ (win 1 B) := by
  rcases le_total 0 d with h|h
  · rw [max_eq_left h, ℓ.win_posWidth B h, mul_comm]
  · rw [max_eq_right h, zero_mul, ← ℓ.bGap_win]
    apply ℓ.bGap_of_le
    simpa using BL.move_mono (le_refl (BL.base B)) (neg_nonneg.mpr h)

end OAI.NumberTheory.Langlands.Length
