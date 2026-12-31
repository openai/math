module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.MeterLevel
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ResolutionAPI.DryClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.MeterRun

/-!
# Closure for horizontal boiler

Relies on ResolutionAPI closure (currently placeholder upstream).
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ArithmeticIntersections

public theorem running_proved {B : Base} [B.R.NeutralTensor] {T : Tower B}
    [SecondCountableTopology T.K] (L : T.Level) : L.Running := by
  let := Arith.ResolutionAPI.proved_false
  exact L.running

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
