module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Jets.Motion
import OAI.NumberTheory.Langlands.WeightMonodromy.Jets.Aloft
import OAI.NumberTheory.Langlands.WeightMonodromy.Bell
import OAI.NumberTheory.Langlands.WeightMonodromy.Echo.EchoClosure
import OAI.NumberTheory.Langlands.WeightMonodromy.Jets.RoomClosure
import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.RollerClosure
import OAI.NumberTheory.Langlands.WeightMonodromy.MT.ConstructClosure
import OAI.ArithmeticGeometry.Langlands.BranchClosure
import OAI.NumberTheory.Langlands.EN.HeatGradeClosure

/-! # Closure for active motion -/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jets

open ArithmeticGeometry.Langlands

attribute [local instance]
  engineRoom Echo.hasConsole boxBranchAPI Thread.rollerAPI
  MT.opticAPI MT.inputAPI EN.heatGrade

public theorem motionAPI : MotionAPI := by
  exact motion_proof Echo.hasConsole (fun O _ => Bell.build O)

end OAI.NumberTheory.Langlands.WeightMonodromy.Jets
