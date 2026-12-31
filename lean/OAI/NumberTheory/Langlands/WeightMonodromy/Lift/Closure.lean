module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Lift.GlobalLift.GlobalAPI
public import OAI.NumberTheory.Langlands.Period.Closure
import OAI.NumberTheory.Langlands.WeightMonodromy.Lift.Global
import OAI.NumberTheory.Langlands.WeightMonodromy.Lift.LocalInput
import OAI.NumberTheory.Langlands.LocalWD.FrameSourceClosure

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Lift

open scoped ArithmeticGeometry.Langlands.FF.Canonical Period.Canonical

public theorem globalLift : GlobalLift := by
  exact globalLift_of_frames LocalWD.frameSource localInput

end OAI.NumberTheory.Langlands.WeightMonodromy.Lift
