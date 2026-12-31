module

public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Swan
import OAI.NumberTheory.Langlands.LatticeModifications.Iris.EWSwitch.Games
import OAI.NumberTheory.Langlands.RotorKit
import OAI.NumberTheory.Langlands.Serre.AbelClosure

/-! # Closure for satellite marker switch -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Iris.Swan

theorem kit : Kit := by
  let := semiRotorKit.{0,0}
  exact EWSwitch.confirm

end OAI.NumberTheory.Langlands.LatticeModifications.Iris.Swan
