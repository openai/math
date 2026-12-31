module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.PictureAPI
import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.PictureProof
import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.SensorClosure
import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.PolygonClosure
import OAI.NumberTheory.Langlands.LMS.CenterClosure

/-! Picture law, assembling dependencies. -/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Thread

public theorem pictureAPI : PictureAPI :=
  @pictureAPI_proof sensorAPI polygonAPI LMS.centerAPI

end OAI.NumberTheory.Langlands.WeightMonodromy.Thread
