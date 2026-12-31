module

public import OAI.NumberTheory.Langlands.LatticeModifications.Test.Slab

import OAI.NumberTheory.Langlands.LatticeModifications.Test.SlabProof
import OAI.NumberTheory.Langlands.LatticeModifications.Test.PricingClosure
import OAI.NumberTheory.Langlands.Probe.Closure

/-! Slab closure. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Test

attribute [local instance] operatorLaw pianoLaw tariffLaw

public theorem slabLaw : SlabLaw := by
  exact slab_assembly

end OAI.NumberTheory.Langlands.LatticeModifications.Test
