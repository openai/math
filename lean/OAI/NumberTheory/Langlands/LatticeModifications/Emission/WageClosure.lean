module

public import OAI.NumberTheory.Langlands.LatticeModifications.ResizeBudget
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Spend
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.ResizeClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Close.AngleClose
import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Close.BerthClose
import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Close.ServiceClose
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge.DialLaw.CloseDial
import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw.CloseDay
import OAI.NumberTheory.Langlands.BookClose
import OAI.NumberTheory.Langlands.LatticeModifications.SealClose

/-!
# Resize wage closure

Closure wiring; results subject to upstream proofs and CI.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission

attribute [local instance]
  enlargeOk
  Teller.Close.angle
  Teller.Close.berth
  Teller.Close.deposit
  PIT.Forge.DialLaw.proved
  DayLaw.proved
  Lab.BookLaw.proved
  sealLaw
  Price.InitialAPI.proved

public theorem resizeWageOk : ResizeWageLaw := by
  exact spend

end OAI.NumberTheory.Langlands.LatticeModifications.Emission
