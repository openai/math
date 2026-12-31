module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.KeeperAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Actuate

/-!
# Closure: KeeperAPI
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Qualify

theorem KeeperAPI.proved : KeeperAPI := by
  exact actuate.2

end OAI.NumberTheory.Langlands.FundamentalCurve.Qualify
