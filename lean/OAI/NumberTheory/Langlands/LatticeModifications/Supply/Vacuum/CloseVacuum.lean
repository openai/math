module

public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum.Excess
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum.Production
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum.Echo
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.CloseCol
import OAI.NumberTheory.Langlands.RotorKit

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum

theorem VacuumKit.proved : VacuumKit := by
  have := couple
  have := colKit
  have : RotorKit.{0,0} := rotorKit
  exact makeVacuum

theorem SlimKit.proved : SlimKit := by
  have := couple
  have := colKit
  have : RotorKit.{0,0} := rotorKit
  exact makeSlim

end OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum
