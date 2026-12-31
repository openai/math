module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.SensorAPI
import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.SensorProof
import OAI.NumberTheory.Langlands.Bose.Closure
import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Closure
import OAI.NumberTheory.Langlands.LMS.CenterClosure

/-! Sensor energy law, assembling dependencies. -/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Thread

public theorem sensorAPI : SensorAPI :=
  @sensorAPI_proof threadAPI LMS.centerAPI Tensor.sheetAPI Bose.freshWindowAPI Bose.betaAPI

end OAI.NumberTheory.Langlands.WeightMonodromy.Thread
