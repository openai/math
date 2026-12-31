module

public import OAI.NumberTheory.Langlands.LatticeModifications.Witness.Witness
import OAI.NumberTheory.Langlands.LatticeModifications.Fringe.Feld

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications

theorem Witness.api (p : ℕ) [Fact p.Prime] : Witness.API p := by
  constructor
  · intro K _ _ _ n d L h m
    exact Fringe.seed_exists h m
  · intro K _ _ _ _ n d L h m v hv e
    exact Fringe.feld h m hv e

namespace Concrete

attribute [scoped instance] Witness.api

end Concrete

end OAI.NumberTheory.Langlands.LatticeModifications
