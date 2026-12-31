module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lamp.HomeAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.CitiesClosure

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Concrete

open Wall Lamp

theorem lampHomeAPI (R : Roster) [ReelBase R] [Subsingleton R.I] : HomeAPI R := by
  exact (lampCities R).1

attribute [scoped instance 100] lampHomeAPI

end OAI.NumberTheory.Langlands.LatticeModifications.Concrete
