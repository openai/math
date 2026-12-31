module

public import OAI.NumberTheory.Langlands.LatticeModifications.Flight.FundAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Flight.FairFundAPI.FairFundClosure

/-! Bank inversion and lifting. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Flight

public theorem FundAPI.proved : FundAPI := by
  have := FairFundAPI.proved
  exact fundAPI_of_fair

end OAI.NumberTheory.Langlands.LatticeModifications.Flight
