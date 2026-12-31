module

public import OAI.NumberTheory.Langlands.FundamentalCurve.RenewalParadeAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.PennantRates
import OAI.NumberTheory.Langlands.FundamentalCurve.RatesAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.SetupPricesAPI

/-! # Renewal closure: PennantAPI -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve

public theorem PennantAPI.proof : PennantAPI := by
  let := RatesAPI.proof
  let := SetupPricesAPI.proof
  exact PennantAPI.of_rates

end OAI.NumberTheory.Langlands.FundamentalCurve
