module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.AnalyticAPI.Analytic
import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.AnalyticProof
import OAI.NumberTheory.Langlands.Bose.Closure
import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Closure
import OAI.NumberTheory.Langlands.Tensor.ScoresClosure
import OAI.NumberTheory.Langlands.Rack.Derive

/-! Analytic law, assembling dependencies. -/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Thread

public theorem analyticAPI : AnalyticAPI :=
  @analyticAPI_proof Tensor.sheetAPI threadAPI Bose.readAPI Bose.chordAPI Bose.betaAPI
    Bose.freshWindowAPI Tensor.scoreAPI Rack.quadraticAPI

end OAI.NumberTheory.Langlands.WeightMonodromy.Thread
