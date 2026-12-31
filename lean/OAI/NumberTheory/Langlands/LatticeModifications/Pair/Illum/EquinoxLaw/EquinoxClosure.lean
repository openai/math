module
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Equinox
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.EquinoxProof
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge.EarlyBird
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CloseSea
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CloseStone
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.Close

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open PIT

attribute [local instance]
  bareHand Forge.burstLaw openWater keystoneLaw Upper.close

public theorem EquinoxLaw.proved : EquinoxLaw := by
  exact equinoxLaw

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
