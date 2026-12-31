module

public import Mathlib.Algebra.Order.Positive.Field
public import Mathlib.Basic.Real.Basic

/-!
# Positive real numbers
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

/-- Positive real number. We write `0 < x` rather than `x ∈ Set.Ioi 0` to use the
commutative group structure from `Mathlib.Algebra.Order.Positive.Field`. -/
abbrev PosReal := {x : ℝ // 0 < x}

end OAI.NumberTheory.Langlands
