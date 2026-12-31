module

public import OAI.NumberTheory.Langlands.LatticeModifications.Halcyon.Shift.Days
import OAI.NumberTheory.Langlands.LatticeModifications.Halcyon.DaysProof
import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw.CloseDay
import OAI.NumberTheory.Langlands.LatticeModifications.DayPlusLaw.ClosePlus
import OAI.NumberTheory.Langlands.BookClose
import OAI.NumberTheory.Langlands.LatticeModifications.SealClose
import OAI.NumberTheory.Langlands.Price.DeformationClosure

/-!
# Closure of entry upgrade and thrift transfer
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Halcyon

set_option autoImplicit false

theorem shift : Shift := by
  exact @across DayLaw.proved DayPlusLaw.proved Lab.BookLaw.proved sealLaw
    BUP.Law.proved Price.deformation_closed Price.InitialAPI.proved

end OAI.NumberTheory.Langlands.LatticeModifications.Halcyon
