module

public import OAI.NumberTheory.Langlands.LatticeModifications.Currency.Alpha.Chains
import OAI.NumberTheory.Langlands.LatticeModifications.Currency.Alpha.ChainProof
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.LiftClosure

/-!
# Discharging the chain law
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Currency.Alpha

universe u

theorem provedChainLaw : ChainLaw.{u} := by
  have := Pair.WelcomeAPI.proved
  exact chainLaw

end OAI.NumberTheory.Langlands.LatticeModifications.Currency.Alpha
