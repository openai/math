module

public import OAI.NumberTheory.Langlands.PosReal
public import Mathlib.Data.EReal.Inv

/-! # Scaling by time -/

public section

namespace OAI.NumberTheory.Langlands.PosReal

variable (t : PosReal)

theorem scale_nonneg : 0 ≤ (t.val : EReal) := EReal.coe_nonneg.mpr t.property.le

theorem scale_le {x y : EReal} : ↑t.val * x ≤ ↑t.val * y ↔ x ≤ y := by
  constructor
  · intro h
    have h' := mul_le_mul_of_nonneg_left h (scale_nonneg t⁻¹)
    rw [← mul_assoc, ← mul_assoc, ← EReal.coe_mul] at h'
    change ↑(t.val⁻¹ * t.val) * x ≤ ↑(t.val⁻¹ * t.val) * y at h'
    rwa [inv_mul_cancel₀ t.property.ne', EReal.coe_one, one_mul, one_mul] at h'
  · exact (mul_le_mul_of_nonneg_left · (scale_nonneg t))

theorem scale_inj {x y : EReal} : ↑t.val * x = ↑t.val * y ↔ x = y := by
  rw [le_antisymm_iff, scale_le, scale_le, ← le_antisymm_iff]

end OAI.NumberTheory.Langlands.PosReal
