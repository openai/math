module

public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Construct
import OAI.NumberTheory.Langlands.WeightMonodromy.MT.InputProof
import OAI.NumberTheory.Langlands.WeightMonodromy.MT.OpticalProof
import OAI.NumberTheory.Langlands.WeightMonodromy.MT.MeterClosure
import OAI.NumberTheory.Langlands.EN.EmitterClosure
import OAI.NumberTheory.Langlands.EN.UltraClosure
import OAI.NumberTheory.Langlands.Bose.Closure
import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.SensorClosure
import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.PictureClosure
import OAI.NumberTheory.Langlands.WeightMonodromy.MT.RayClosure

public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.MT

attribute [local instance]
  EN.emHeatTheorem EN.ultraResults Bose.freshAPI
  Thread.sensorAPI Thread.pictureAPI rayAPI

theorem inputAPI : InputAPI := by
  exact inputProof

theorem opticAPI : OpticAPI := by
  have := inputAPI
  exact opticalProof finiteAPI tapAPI

end OAI.NumberTheory.Langlands.WeightMonodromy.MT
