module

public import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.SwapKit
import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.SwapProof
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.WindingsClosure
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CloseSea

namespace OAI.NumberTheory.Langlands.LatticeModifications.Clerk

public theorem swapKit : SwapKit := by
  exact @swapProof PIT.towKit PIT.openWater

end OAI.NumberTheory.Langlands.LatticeModifications.Clerk
