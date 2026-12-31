module

public import OAI.NumberTheory.Langlands.LatticeModifications.Currency.CoreAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.HubClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Trial

/-!
# Activation of abstract Ledger API
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Currency

universe u w

public theorem LedgerAPI.proved : LedgerAPI.{u,w} := by
  exact @ledgerAPI Pair.PlotAPI.proved Pair.ValueAPI.proved
    Pair.RiseAPI.proved Exchange.trialAPI

end OAI.NumberTheory.Langlands.LatticeModifications.Currency
