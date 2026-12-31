module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Hull.API
import OAI.NumberTheory.Langlands.FundamentalCurve.Hull.VertexPay

/-!
# Closure of the reactor wiring
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Hull

open ED ED.Code

theorem hullAPI [Division] [TorsionData] [Phases] [ConfigLaw] : HullAPI := by
  let : PayrollAPI := payrollAPI
  exact wiring

end OAI.NumberTheory.Langlands.FundamentalCurve.Hull
