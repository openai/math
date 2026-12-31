module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Metered
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Register
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CloseSea
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.CoreLaw.CoreClosure

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

theorem metered : Metered := by
  exact @register CoreLaw.proved PIT.harborCore PIT.openWater

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
