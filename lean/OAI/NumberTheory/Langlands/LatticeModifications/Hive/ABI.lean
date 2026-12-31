module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hive.Raw
import OAI.NumberTheory.Langlands.LatticeModifications.Hive.Honey.Pour
import OAI.NumberTheory.Langlands.LatticeModifications.Hive.Honey.AlphaClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Hive.Honey.LeakClosure

/-! Honey: the split shear. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Hive

public theorem honey : Raw := by
  exact @Honey.make @Honey.alpha Honey.leakLaw @Honey.railLaw

end OAI.NumberTheory.Langlands.LatticeModifications.Hive
