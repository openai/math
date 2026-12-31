module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Roller
import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.RollerProof
import OAI.NumberTheory.Langlands.WeightMonodromy.MT.ConstructClosure
import OAI.NumberTheory.Langlands.Bose.FreshProof
import OAI.NumberTheory.Langlands.Tensor.Closure
import OAI.NumberTheory.Langlands.EN.HeatGradeClosure
import OAI.NumberTheory.Langlands.EN.EmitterClosure

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Thread

public theorem rollerAPI : RollerAPI := by
  exact @rollerProof MT.opticAPI (@Bose.fresh_of_reduction Tensor.reductionAPI)
    EN.heatGrade EN.emCoreTheorem

end OAI.NumberTheory.Langlands.WeightMonodromy.Thread
