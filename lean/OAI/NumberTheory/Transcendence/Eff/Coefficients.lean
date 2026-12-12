module

public import OAI.NumberTheory.Transcendence.Basic

/-! # Coefficient structures for effective period presentations -/

public section

namespace OAI.NumberTheory.Transcendence.Effective

theorem realCharZero : CharZero ℝ := inferInstance

attribute [local instance 2000] realCharZero in
theorem realAlgebraicFieldSubsemiring : SubsemiringClass (IntermediateField ℚ ℝ) ℝ :=
  inferInstance

theorem algebraicFieldSubsemiring : SubsemiringClass (IntermediateField ℚ ℂ) ℂ := inferInstance

end OAI.NumberTheory.Transcendence.Effective
