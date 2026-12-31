module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.RealizeAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Actuate

/-!
# RealizeAPI closure
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Qualify

theorem RealizeAPI.proved : RealizeAPI := by
  exact actuate.1

end OAI.NumberTheory.Langlands.FundamentalCurve.Qualify
