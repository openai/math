module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Post
import OAI.NumberTheory.Langlands.LatticeModifications.Lander.GroundClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Lander.GearClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Author.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.ShellProof.ShellClosure

/-! # Hatch activation kit (closure) -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lander

attribute [local instance]
  ShellProof.shellAPI groundKit gearUpKit
  Author.Closure.folioKit

theorem hatchKit : HatchKit := by
  exact hatchProof

end OAI.NumberTheory.Langlands.LatticeModifications.Lander
