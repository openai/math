module

public import OAI.NumberTheory.Langlands.Price.PeakAPI
import OAI.NumberTheory.Langlands.Price.Highland.Alpine.Spec
import OAI.NumberTheory.Langlands.BUP.UltraClosure

/-!
# Peak scaling closure

Via upstream UltraClosure.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Price

theorem peakAPI : PeakAPI := by
  let := BUP.law_closed
  exact Highland.Alpine.closedPeak

end OAI.NumberTheory.Langlands.Price
