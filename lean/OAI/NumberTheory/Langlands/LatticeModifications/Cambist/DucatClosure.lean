module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cambist.Ducat
import OAI.NumberTheory.Langlands.LatticeModifications.Cambist.Adjust.Both
import OAI.NumberTheory.Langlands.LatticeModifications.Cambist.HaloClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.PrintingClosure

/-!
# Closure for capacity
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cambist

open Set

/-- Capacity financing. -/
theorem ducat : Ducat := by
  exact @Adjust.ducat_of Custodian.printingKit (@halo)

end OAI.NumberTheory.Langlands.LatticeModifications.Cambist
