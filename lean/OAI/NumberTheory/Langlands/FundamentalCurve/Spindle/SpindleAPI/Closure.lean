module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.SpindleAPI.API
import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.CutLine
import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Vertical
import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.RadioClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.StopAPI.StopClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.EnergyTheory.EnergyClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.FuelClosureLimAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Pin.Comparison

public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle

theorem SpindleAPI.proved : SpindleAPI := by
  let := Entangle.EnergyTheory.proved.{0}
  let := Entangle.limAPI.{0,0,0}
  let := StopAPI.proved
  let := radioAPI
  exact splice_final Var.Pin.comparisonTheorem vertical

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
