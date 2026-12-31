module

public import OAI.NumberTheory.Langlands.LMS.Defs

/-! A shear criterion for order. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LMS

variable {C : Ac} [Tensor C] [Rows C] {t : Bool} (S : LMS C t) {A : Row C}

theorem shear_sum_eq_iff (x y : S A) :
    S.act (.shear (.refl A) (aid _)) (S.sum .rfl x y) = S.sum .rfl x y ↔ x ≤ y := by
  rw [← gap_eq_zero, ← gap_shear, mul_eq_zero, or_iff_right (by norm_num : (2:ℝ) ≠ 0),
    gap_eq_zero]
  exact ⟨Eq.le, fun h => eq_of_le_of_rk_ge h (S.rk_act ..).ge⟩

end OAI.NumberTheory.Langlands.LMS
