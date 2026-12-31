module

public import OAI.NumberTheory.Langlands.LatticeModifications.RankCoinLaw.RankCoin
import OAI.NumberTheory.Langlands.DG.IntegerStepComplete

import OAI.NumberTheory.Langlands.BUP.UltraClosure

/-! # Closing RankCoinLaw -/

namespace OAI.NumberTheory.Langlands.LatticeModifications
open DG

public theorem rankCoinLaw [BUP.Law] : RankCoinLaw := by
  exact {
    complete {_} U {_ _ _ W} _ _ _ _ _ :=
      Db.price_step_complete U (fun i => (W i).C)
        (fun _ _ _ _ e => Stock.Sound.split _ e)
  }

public theorem RankCoinLaw.proved : RankCoinLaw := by
  have := BUP.law_closed
  exact rankCoinLaw

end OAI.NumberTheory.Langlands.LatticeModifications
