module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.CircuitAPI.Circuit
import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.CircuitProof
import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.RollerClosure
import OAI.NumberTheory.Langlands.WeightMonodromy.MT.ConstructClosure
import OAI.NumberTheory.Langlands.WeightMonodromy.WChip.ChipConstruction
import OAI.NumberTheory.Langlands.EN.HeatGradeClosure

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Sight

public theorem circuitAPI : CircuitAPI := by
  exact @circuitProof MT.inputAPI MT.opticAPI WChip.construction EN.heatGrade Thread.rollerAPI

end OAI.NumberTheory.Langlands.WeightMonodromy.Sight
