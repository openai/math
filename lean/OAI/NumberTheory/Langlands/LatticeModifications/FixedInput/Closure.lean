module

public import OAI.NumberTheory.Langlands.LatticeModifications.FixedInput.Incidence
import OAI.NumberTheory.Langlands.LatticeModifications.FixedInput.Effect

import OAI.NumberTheory.Langlands.AG.Grass.Closure
import OAI.NumberTheory.Langlands.AG.CohomologyClosure
import OAI.NumberTheory.Langlands.AG.HigherClosure
import OAI.NumberTheory.Langlands.AG.LengthClosure
import OAI.NumberTheory.Langlands.AG.PushClosure

namespace OAI.NumberTheory.Langlands.LatticeModifications.FixedInput

open scoped AG.Concrete

public theorem effect (k : Type) [Field k] : Effect k := by
  exact effect_mod k

end OAI.NumberTheory.Langlands.LatticeModifications.FixedInput
