module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hive.Honey.Alpha
import OAI.NumberTheory.Langlands.LatticeModifications.Hive.Honey.AlphaProof

/-!
# Mixing matrix closure
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Hive.Honey

theorem alpha : AlphaLaw := by
  exact alphaProof

end OAI.NumberTheory.Langlands.LatticeModifications.Hive.Honey
