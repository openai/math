module

public import OAI.NumberTheory.Langlands.LatticeModifications.Permafrost.Press
import OAI.NumberTheory.Langlands.LatticeModifications.Permafrost.Table.Sky.Activate
import OAI.NumberTheory.Langlands.LatticeModifications.Medallion.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Sponge.BlazeClosure

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Permafrost

theorem press : Press := by
  have := Medallion.haveAPI
  constructor
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ h
  exact Table.Sky.issue Sponge.blaze h

end OAI.NumberTheory.Langlands.LatticeModifications.Permafrost
