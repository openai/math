module

public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Purse
import OAI.NumberTheory.Langlands.LatticeModifications.Peak.WalletCash
import OAI.NumberTheory.Langlands.LatticeModifications.CashClose
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.BookProofClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Peak.CloseDesk
import OAI.NumberTheory.Langlands.LatticeModifications.Test.CarryProof
import OAI.NumberTheory.Langlands.LatticeModifications.Test.CoeffProof
import OAI.NumberTheory.Langlands.LatticeModifications.Test.FareCheckpoint
import OAI.NumberTheory.Langlands.LatticeModifications.ClosePush
import OAI.NumberTheory.Langlands.DG.DeepClose
import OAI.NumberTheory.Langlands.Price.BrodyProof
import OAI.NumberTheory.Langlands.BUP.UltraClosure
import OAI.NumberTheory.Langlands.Price.InitialProof
import OAI.NumberTheory.Langlands.LatticeModifications.Peak.CloseFacade
import OAI.NumberTheory.Langlands.Probe.Closure

/-!
# Wallet activation
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Peak

attribute [local instance]
  cashLaw havePushLaw AuditLaw.proved
  Lab.bookLaw DG.roofLaw
  Price.brody_closed BUP.law_closed Price.initialAPI_closed
  Test.carry Test.coeff Facade.Law.proved

theorem walletLaw : WalletLaw := by
  obtain ⟨_,_,_,_,_,_⟩ := Test.fare_checkpoint
  exact wallet_assembled

end OAI.NumberTheory.Langlands.LatticeModifications.Peak
