module

public import OAI.NumberTheory.Langlands.LatticeModifications.Seal.Relative
import OAI.NumberTheory.Langlands.LatticeModifications.Seal.Load
import OAI.NumberTheory.Langlands.DG.LaxProof
import OAI.NumberTheory.Langlands.DG.DeepClose

/-! Comparing through a lax comma (Bearing, Load). -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Seal

public theorem relativeLaw : RelativeLaw := by
  have := DG.strictifyLaw
  have := DG.proveLaxLaw
  exact relative_proof

end OAI.NumberTheory.Langlands.LatticeModifications.Seal
