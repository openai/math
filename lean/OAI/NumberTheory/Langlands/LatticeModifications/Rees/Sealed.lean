module
public import OAI.NumberTheory.Langlands.LatticeModifications.Rees.DuoPass
import OAI.NumberTheory.Langlands.LatticeModifications.Rees.Transfer
import OAI.NumberTheory.Langlands.LatticeModifications.Rees.Remit
import OAI.NumberTheory.Langlands.LatticeModifications.ClosePush

import OAI.NumberTheory.Langlands.DG.DeepClose
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.Close
import OAI.NumberTheory.Langlands.LatticeModifications.CloseMint
import OAI.NumberTheory.Langlands.BUP.UltraClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Peak.CloseDesk
/-!
# Closure of actual specialization kernel
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rees
open Peak DG

theorem specialization [Serre.Available.{0}] : KioskLaw := by
  have := havePushLaw
  have := moritaLaw
  have := rallyLaw
  have := roofLaw
  have := PIT.Upper.close
  have := haveCoinLaw
  have := BUP.law_closed
  have := havePileLaw
  have := MailLaw.proved
  exact kioskLaw

end OAI.NumberTheory.Langlands.LatticeModifications.Rees
