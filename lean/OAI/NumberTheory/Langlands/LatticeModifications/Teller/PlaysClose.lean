module

public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.PlaysLaw.Theater

import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Close.SellClose
import OAI.NumberTheory.Langlands.LatticeModifications.VigilClose

/-! Closure: plays law -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Teller

public theorem playsLaw : PlaysLaw := by
  let := Close.sell
  let := VigilAPI.done
  exact { plays h := ⟨h.equipped,VigilAPI.flush h⟩ }

end OAI.NumberTheory.Langlands.LatticeModifications.Teller
