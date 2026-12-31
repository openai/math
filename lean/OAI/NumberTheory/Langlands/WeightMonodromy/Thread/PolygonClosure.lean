module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Polygon
import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Closure
import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Band
import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.PolyProof
import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.PolygonRaw
import OAI.NumberTheory.Langlands.Bose.Closure
import OAI.NumberTheory.Langlands.Tensor.WidthClosure

/-! # Polygon closure -/

public section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Thread

attribute [local instance]
  threadAPI Tensor.sheetAPI Bose.freshWindowAPI Tensor.widthAPI Thermal.clearAPI

theorem polygonAPI : PolygonAPI := by
  constructor
  · intro _ _ T
    exact T.polygonRawLaw
  · intro _ _ T M
    exact polyLaw_of_raw T.polygonRawLaw M

end OAI.NumberTheory.Langlands.WeightMonodromy.Thread
