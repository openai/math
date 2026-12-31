module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Storm.Ancestral.Ancestry
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Storm.DriverAux
import OAI.NumberTheory.Langlands.WeightMonodromy.Dawn.CommonClosure
import OAI.NumberTheory.Langlands.WeightMonodromy.Dawn.Final
import OAI.NumberTheory.Langlands.WeightMonodromy.Thick.FoundryClosure
import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.CabinetClosure

/-!
# Driver wiring
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Storm

public theorem ancestral : Ancestral := by
  let := Dawn.common
  let := Dawn.dawnAPI
  let := Thick.foundryAPI
  let := Sight.parallelBaseReady
  exact ancestralAux

end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Storm
