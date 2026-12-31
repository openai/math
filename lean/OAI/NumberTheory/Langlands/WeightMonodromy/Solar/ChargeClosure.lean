module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Solar.Harvest
import OAI.NumberTheory.Langlands.WeightMonodromy.Solar.Charge
import OAI.NumberTheory.Langlands.WeightMonodromy.Solar.Kick
import OAI.NumberTheory.Langlands.WeightMonodromy.Solar.SeatsProof
import OAI.NumberTheory.Langlands.Tensor.SheetClosure
import OAI.NumberTheory.Langlands.Tensor.ForkProof
import OAI.NumberTheory.Langlands.Tensor.WidthClosure
import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Closure

/-!
# Closing charge API

Via upstream closures.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Solar

theorem chargeAPI : ChargeAPI := by
  have := Tensor.sheetAPI
  have := Tensor.forkAPI
  have := Tensor.widthAPI
  have := Thread.connectAPI
  have := Thread.threadAPI
  have := seats
  have := kick
  exact charge

end OAI.NumberTheory.Langlands.WeightMonodromy.Solar
