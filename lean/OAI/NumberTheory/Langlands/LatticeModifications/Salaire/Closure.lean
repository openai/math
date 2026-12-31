module

public import OAI.NumberTheory.Langlands.LatticeModifications.Salaire.Contract
import OAI.NumberTheory.Langlands.LatticeModifications.Salaire.Proof
import OAI.NumberTheory.Langlands.LatticeModifications.Hold.CacheClosure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.ClosePod
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.Close
import OAI.NumberTheory.Langlands.CatClimb

@[expose] public section

set_option autoImplicit false
noncomputable section
open Filter

namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Salaire

open ArithmeticShtukas

theorem law : Law := by
  have income : Income := by
    intro _ K _ I S x U m Y h
    have := ci h
    exact U.ranked_climb _
  let := PIT.Upper.close
  let := Hold.api
  exact proof Bear.haveOnePinLaw Bear.havePodLaw income

end Salaire

end OAI.NumberTheory.Langlands.LatticeModifications
