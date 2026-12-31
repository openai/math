module

public import OAI.NumberTheory.Langlands.Panel.EvalAPI
import OAI.NumberTheory.Langlands.Panel.PanelBookProof
import OAI.NumberTheory.Langlands.Panel.PanelSplitProof
import OAI.NumberTheory.Langlands.Panel.EvalProof
import OAI.NumberTheory.Langlands.Panel.PrefixProof

/-! Closure. -/

namespace OAI.NumberTheory.Langlands.Panel

attribute [local instance] bookAPI splitAPI

public theorem evalAPI : EvalAPI := evalAPI_of_panel

public theorem prefixAPI : PrefixAPI := prefixAPI_of_panel

public theorem copyAPI : CopyAPI := copyAPI_of_panel

end OAI.NumberTheory.Langlands.Panel
