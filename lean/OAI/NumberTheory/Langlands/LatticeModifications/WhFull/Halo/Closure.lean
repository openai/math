module

public import OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Halo.Answer
import OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Halo.Proof
import OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Impeller.Closure

/-!
Closure for Halo reading.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Halo

theorem haloLaw : HaloLaw := by
  exact @haloProof Impeller.foilLaw

end OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Halo
