module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Permute
import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.PermuteProof
import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.AnalyticClosure
import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.PictureClosure
import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.SensorClosure
import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Closure
import OAI.NumberTheory.Langlands.Bose.Closure
import OAI.NumberTheory.Langlands.EN.ActionClosure

/-! Permutation criterion, assembling dependencies. -/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Thread

public theorem permuteAPI : PermuteAPI := by
  exact @permuteAPI_proof analyticAPI EN.liftActionAPI pictureAPI sensorAPI threadAPI
    Bose.readAPI Bose.chordAPI

end OAI.NumberTheory.Langlands.WeightMonodromy.Thread
