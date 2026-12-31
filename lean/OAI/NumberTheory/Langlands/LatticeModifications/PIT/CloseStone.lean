module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Bare.HandLaw.BareLaw
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.StoneFinal
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CloseSea

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

theorem keystoneLaw : KeystoneLaw := by
  exact @keystoneLaw_follows openWater harborCore bidLaw

theorem bareHandLaw : Bare.HandLaw := by
  exact @bareHandLaw_follows openWater harborCore bidLaw bareHand

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
