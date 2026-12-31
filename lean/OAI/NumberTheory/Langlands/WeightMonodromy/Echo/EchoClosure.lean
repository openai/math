module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Echo.Results.EchoResults
public import OAI.NumberTheory.Langlands.WeightMonodromy.Listen
import OAI.NumberTheory.Langlands.WeightMonodromy.Echo.MeterSound
import OAI.NumberTheory.Langlands.WeightMonodromy.Echo.EchoSound
import OAI.NumberTheory.Langlands.EN.EmitterClosure
import OAI.NumberTheory.Langlands.WeightMonodromy.MT.MeterClosure
import OAI.NumberTheory.Langlands.WeightMonodromy.MT.JoinClosure

/-!
# Closing echo assumptions
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Echo

open EN MT

attribute [local instance] emErrorTheorem finiteAPI tapAPI shadeJoinAPI

public theorem hasConsole (B : Bank) [B.OK] : Console B :=
  consoleFrom

public theorem results : Results where
  api _ := sound
  meter B := (hasConsole B).meter

end OAI.NumberTheory.Langlands.WeightMonodromy.Echo
