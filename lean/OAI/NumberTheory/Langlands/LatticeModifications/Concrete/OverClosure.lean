module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lamp.OverAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.CitiesClosure

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Concrete

open Wall Lamp

theorem lampOverAPI (R : Roster) [ReelBase R] [Subsingleton R.I] : OverAPI R := by
  exact (lampCities R).2.1

attribute [scoped instance 100] lampOverAPI

end OAI.NumberTheory.Langlands.LatticeModifications.Concrete
