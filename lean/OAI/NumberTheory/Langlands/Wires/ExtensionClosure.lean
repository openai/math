module

public import OAI.NumberTheory.Langlands.Wires.MatMap
public import OAI.NumberTheory.Langlands.Wires.Restrict

import OAI.NumberTheory.Langlands.Wires.MatMap.Mural
import OAI.NumberTheory.Langlands.Wires.Festival

/-! Closure of the extension and restriction kits. -/

public section

namespace OAI.NumberTheory.Langlands

theorem Wires.extensionKit : Wires.ExtensionKit := by
  exact Wires.MatMap.Mural.kit

theorem Wires.restrictionKit : Wires.RestrictionKit := by
  exact @Wires.Fresco.restriction Wires.extensionKit

end OAI.NumberTheory.Langlands
