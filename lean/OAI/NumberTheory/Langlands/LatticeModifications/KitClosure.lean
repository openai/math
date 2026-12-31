module
public import OAI.NumberTheory.Langlands.LatticeModifications.DayKit.Kit
import OAI.CategoryTheory.Langlands.Kits
import OAI.NumberTheory.Langlands.VelocityClosure
import OAI.NumberTheory.Langlands.Wires.ExtensionClosure
import OAI.NumberTheory.Langlands.Serre.AbelClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveSunClosure
import OAI.NumberTheory.Langlands.LatticeModifications.TrajClosure

namespace OAI.NumberTheory.Langlands.LatticeModifications

open CategoryTheory.Langlands ArithmeticIntersections

public theorem dayKit_exists : Nonempty DayKit := by
  exact ⟨@DayKit.mk genericKit velocityKit Wires.extensionKit Serre.available
    Arith.haveSun haveLocale⟩

end OAI.NumberTheory.Langlands.LatticeModifications
