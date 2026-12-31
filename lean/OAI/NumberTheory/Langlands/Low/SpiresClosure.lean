module

public import OAI.NumberTheory.Langlands.Low.Brew
import OAI.NumberTheory.Langlands.Low.Spires.Ignite
import OAI.NumberTheory.Langlands.LawProof
import OAI.NumberTheory.Langlands.WindowProof

/-!
Closure for `Low.ChurchAPI` from `Low.Spires`.
-/

public section

namespace OAI.NumberTheory.Langlands.Low

theorem churchAPI [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] :
    ChurchAPI := by
  exact Spires.api

end OAI.NumberTheory.Langlands.Low
