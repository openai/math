module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Farm
import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Farm.Front
import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Farm.Bulk

/-! Assembly of the farm kit. -/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Farm

public theorem proof [Chain.PackingAPI] : API :=
  fun _ h => ⟨front h, slab h, cascade h⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Farm
