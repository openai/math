module

public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.RayAPI
import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Blade
import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.SensorClosure
import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.PictureClosure
import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Closure
import OAI.NumberTheory.Langlands.Bose.Closure

/-! W3 ray law, assembling dependencies. -/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.MT

public theorem rayAPI : RayAPI :=
  @Thread.proveRayAPI Bose.readAPI Bose.chordAPI Bose.betaAPI Tensor.sheetAPI
    Thread.sensorAPI Thread.threadAPI Thread.pictureAPI

end OAI.NumberTheory.Langlands.WeightMonodromy.MT
