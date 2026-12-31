module

public import OAI.NumberTheory.Langlands.Low.Road
import OAI.NumberTheory.Langlands.Low.PlusRoad
import OAI.NumberTheory.Langlands.Low.Condense
import OAI.NumberTheory.Langlands.Transverse.Closure
import OAI.NumberTheory.Langlands.Wires.ExtensionClosure
import OAI.NumberTheory.Langlands.Serre.AbelClosure

/-! Closure of the low actor road theorem. -/

public section

namespace OAI.NumberTheory.Langlands

theorem Low.road : Low.Road := by
  let := Wires.extensionKit.{0,0}
  let := Wires.restrictionKit.{0}
  let := Low.vatAPI
  let := Transverse.approxAPI
  exact Low.mkRoad

end OAI.NumberTheory.Langlands
