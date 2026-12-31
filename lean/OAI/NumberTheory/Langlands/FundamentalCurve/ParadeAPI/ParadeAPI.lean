module

public import OAI.NumberTheory.Langlands.FundamentalCurve.RenewalParadeAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.ParadeRates
import OAI.NumberTheory.Langlands.FundamentalCurve.RatesAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.SetupPricesAPI

/-! # Renewal closure: ParadeAPI -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve

public theorem ParadeAPI.proof [ED.Division] : ParadeAPI := by
  let := RatesAPI.proof
  let := SetupPricesAPI.proof
  exact ParadeAPI.of_rates

end OAI.NumberTheory.Langlands.FundamentalCurve
