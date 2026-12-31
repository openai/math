module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Jets.Projection
import OAI.NumberTheory.Langlands.WeightMonodromy.Jets.FiniteClosure
import OAI.NumberTheory.Langlands.EN.SortTheorem.SortFinal
import OAI.NumberTheory.Langlands.EN.EmitterClosure
import OAI.NumberTheory.Langlands.EN.UltraClosure
import OAI.NumberTheory.Langlands.WeightMonodromy.MT.MeterClosure

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jets

open EN

public theorem engineRoom : EngineRoom := by
  exact {
    toMixer := @Mixer.mk emErrorTheorem ultraResults SortTheorem.proved
    toEntry := entry
    finite := MT.finiteAPI
  }

end OAI.NumberTheory.Langlands.WeightMonodromy.Jets
