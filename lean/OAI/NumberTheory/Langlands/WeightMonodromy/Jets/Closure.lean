module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Jets.Results
import OAI.NumberTheory.Langlands.WeightMonodromy.Jets.Canvas
import OAI.NumberTheory.Langlands.WeightMonodromy.Jets.RoomClosure
import OAI.NumberTheory.Langlands.WeightMonodromy.Bell
import OAI.NumberTheory.Langlands.WeightMonodromy.Echo.EchoClosure
import OAI.NumberTheory.Langlands.WeightMonodromy.Fold.DeskClosure
import OAI.ArithmeticGeometry.Langlands.BranchClosure

/-! # Closure for the local jet theorem -/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jets

open ArithmeticGeometry.Langlands

attribute [local instance] boxBranchAPI engineRoom Fold.deskResults Echo.hasConsole

public theorem results : Results := by
  have : Stamp.Raw := { console := Echo.hasConsole, reed := fun O _ => Bell.build O }
  exact theorem_of_stamps

public theorem closeup : Closeup := by
  exact zoom

end OAI.NumberTheory.Langlands.WeightMonodromy.Jets
