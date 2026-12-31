module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Shop
import OAI.NumberTheory.Langlands.WeightMonodromy.Solar.Conditional
import OAI.NumberTheory.Langlands.WeightMonodromy.Solar.TradingClosure
import OAI.NumberTheory.Langlands.Tensor.EuclideanClosure
import OAI.NumberTheory.Langlands.Tensor.BudgetClosure
import OAI.NumberTheory.Langlands.Bose.Closure
import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.PolygonClosure
import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.SensorClosure
import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.PictureClosure
import OAI.NumberTheory.Langlands.LMS.CenterClosure
import OAI.NumberTheory.Langlands.LMS.ScreenClosure
import OAI.NumberTheory.Langlands.LMS.Stage.ExtensionClosure
import OAI.NumberTheory.Langlands.Tensor.WidthClosure
import OAI.NumberTheory.Langlands.Tensor.SheetClosure
import OAI.NumberTheory.Langlands.Tensor.ScoresClosure
import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Closure
import OAI.NumberTheory.Langlands.Tensor.ForkProof
import OAI.NumberTheory.Langlands.Bose.NuClosure

/-!
# Closing ShopAPI

Assembles proof via `conditional` from Solar.Conditional.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Solar

theorem shopAPI : ShopAPI := by
  exact @conditional Thread.threadAPI Thread.connectAPI Thread.homogeneityAPI
    Thread.splitAPI Thread.polygonAPI Thread.sensorAPI Thread.pictureAPI
    Bose.readAPI Bose.chordAPI Bose.freshAPI Bose.freshWindowAPI Bose.betaAPI
    Tensor.sheetAPI Tensor.forkAPI Tensor.widthAPI Tensor.scoreAPI Tensor.scoreBudgetAPI
    LMS.centerAPI LMS.haveScreen LMS.Stage.gaussianExtension
    tradingAPI Tensor.euclideanAdelic

end OAI.NumberTheory.Langlands.WeightMonodromy.Solar
