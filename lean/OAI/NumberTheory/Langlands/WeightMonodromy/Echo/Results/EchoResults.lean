module

public import OAI.NumberTheory.Langlands.WeightMonodromy.MeterAPI
public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Bank.Laws

/-!
# Echo result

Existence of the echo laws for finite pressure.
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Echo

open EN MT

/-- Public echo laws for the Pulse interface. -/
public class Results : Prop where
  api (G : Geo finiteKit) [Control G] [Split G] : API G
  meter (B : Bank) [B.OK] : MeterAPI B

end OAI.NumberTheory.Langlands.WeightMonodromy.Echo
