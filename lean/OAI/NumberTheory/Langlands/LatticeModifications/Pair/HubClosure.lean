module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.HubAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.RiseAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.TransmitterAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Deal.RegisterOps
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Value
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Deal.Plot
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Transmit
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.QuantAPI.QuantClosure

/-! Closure for abstract gallery, plots and transmission. -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

attribute [local instance] QuantAPI.proved

theorem RegisterAPI.proved : RegisterAPI := by
  exact Deal.registerAPI

theorem ValueAPI.proved : ValueAPI := by
  exact Deal.valueAPI

theorem PlotAPI.proved : PlotAPI := by
  exact Deal.plotAPI

theorem RiseAPI.proved : RiseAPI := by
  exact Deal.riseAPI

theorem TransmitterAPI.proved : TransmitterAPI := by
  exact transmitter

end OAI.NumberTheory.Langlands.LatticeModifications.Pair
