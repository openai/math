module

public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Contest
import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Rink.Trial

/-! Closure of Trial API. -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Exchange

theorem trialAPI : TrialAPI := by
  exact ⟨Rink.trial⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Exchange
