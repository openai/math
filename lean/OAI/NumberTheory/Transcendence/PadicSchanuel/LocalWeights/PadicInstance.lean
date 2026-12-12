module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.Defs
public import Mathlib.NumberTheory.Padics.Complex

/-!
# The nonarchimedean absolute value on p-adic complex numbers

The norm of the completed algebraic closure of ℚₚ defines the absolute
value used in its local price estimates.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

open OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

variable (p : ℕ) [Fact p.Prime]

instance : UltrametricAbsoluteValue ℂ_[p] where
  ν := NormedField.toAbsoluteValue _
  ultrametric := IsUltrametricDist.isNonarchimedean_norm

instance : UltrametricAbsoluteValue.IsNorm ℂ_[p] where
  eq _ := rfl

end OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights
