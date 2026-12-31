module

public import OAI.NumberTheory.Langlands.LatticeModifications.AtlasAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Rialto.AtlasProof

/-! # AtlasAPI closure -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rialto

public theorem AtlasAPI.proved : AtlasAPI := by
  exact atlasProof

end OAI.NumberTheory.Langlands.LatticeModifications.Rialto
