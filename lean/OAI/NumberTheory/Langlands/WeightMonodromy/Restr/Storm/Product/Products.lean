module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Storm.Product
import OAI.NumberTheory.Langlands.WeightMonodromy.Provenance
import OAI.ArithmeticGeometry.Langlands.BranchClosure
import OAI.NumberTheory.Langlands.WeightMonodromy.Echo.EchoClosure
import OAI.NumberTheory.Langlands.WeightMonodromy.MT.ConstructClosure

/-!
# Product result
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Storm.Product

open ArithmeticGeometry.Langlands

public theorem result : Result := by
  exact @resultAux MT.inputAPI MT.opticAPI boxBranchAPI (@Echo.hasConsole)

end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Storm.Product
