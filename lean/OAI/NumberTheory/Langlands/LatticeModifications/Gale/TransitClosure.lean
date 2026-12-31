module

public import OAI.NumberTheory.Langlands.LatticeModifications.Gale.Tuned
public import OAI.NumberTheory.Langlands.LatticeModifications.Gale.Shunting

import OAI.NumberTheory.Langlands.LatticeModifications.Gale.Roll
import OAI.NumberTheory.Langlands.LatticeModifications.Gale.Transit.Tune
import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Swap
import OAI.NumberTheory.Langlands.LatticeModifications.MatchProof

/-! Transit through the quake moves -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Gale

theorem tuningAPI : TuningAPI := by
  exact @Transit.prove_tuning Exchange.swapAPI Wall.matchAPI

theorem shuntingAPI : ShuntingAPI := by
  exact @Transit.prove_shunting Exchange.swapAPI

end OAI.NumberTheory.Langlands.LatticeModifications.Gale
