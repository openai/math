module

public import OAI.NumberTheory.Langlands.FundamentalCurve.RenewalPennantLiftAPI
import OAI.NumberTheory.Langlands.LiftPennant
import OAI.NumberTheory.Langlands.FundamentalCurve.RatesAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.SetupPricesAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.SlotsAPI.SlotsAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.SetupAPI.Setup

/-! # Renewal closure: PennantLiftAPI -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve

public theorem PennantLiftAPI.proof : PennantLiftAPI := by
  let := RatesAPI.proof
  let := SetupPricesAPI.proof
  let := SlotsAPI.proved
  let := Jet.SetupAPI.proved
  exact PennantLiftAPI.of_slots

end OAI.NumberTheory.Langlands.FundamentalCurve
