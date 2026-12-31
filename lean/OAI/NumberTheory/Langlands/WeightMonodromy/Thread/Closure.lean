module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.ThreadConnect
public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Model
public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Homogeneity
public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Split
import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Thermal.Aggregate
import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.ConnectProof
import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.SplitProof
import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Band
import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Lens
import OAI.NumberTheory.Langlands.LMS.Close
import OAI.NumberTheory.Langlands.LMS.ConvolutionClosure
import OAI.ArithmeticGeometry.Langlands.RecoveryClosure
import OAI.NumberTheory.Langlands.Tensor.ForkProof
import OAI.NumberTheory.Langlands.Tensor.SheetClosure
import OAI.NumberTheory.Langlands.Tensor.WidthClosure
import OAI.NumberTheory.Langlands.Tensor.ScoresClosure

/-! # Thread closure -/

public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Thread

open ArithmeticGeometry.Langlands


attribute [local instance]
  Tensor.sheetAPI Tensor.scoreAPI Tensor.forkAPI Tensor.widthAPI
  recoveryAPI Thermal.clearAPI

theorem connectAPI : ConnectAPI := by
  exact connectAPI_of_sheet

theorem threadAPI : ThreadAPI := by
  exact Thermal.api_of_recovery LMS.convolutionAPI

attribute [local instance] threadAPI

theorem homogeneityAPI : HomogeneityAPI := by
  exact homogeneity_of_thread

theorem splitAPI : SplitAPI := by
  exact splitAPI_of_thread

end OAI.NumberTheory.Langlands.WeightMonodromy.Thread
