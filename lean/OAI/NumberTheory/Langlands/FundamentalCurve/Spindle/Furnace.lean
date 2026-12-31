module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Board
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Mixes.Mixer
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Stage.Horizons.VarPinned

/-!
# Background horizons
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle


open scoped Ac
open Var Mirror
variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel C] [Tensor C]
variable {S : Stage M N C}

variable [Measured C] [LengthComplete C]
variable [Abel N] [Measured N] [TensorMeasured C] [Booth S]

/-- Maintained alongside `Booth`. -/
structure Furnace (H : S.Horizons) : Prop where
  pin : H.Pinned Booth.laws
  mix : Mixes H
  cmp : Pin.ComparisonTheorem

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
