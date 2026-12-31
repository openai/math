module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Frequency.Recurrence
import OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights.FrontMid
import OAI.NumberTheory.Langlands.WeightMonodromy.Frequency.Recur
import OAI.NumberTheory.Langlands.WeightMonodromy.WaveReadyFinal
import OAI.NumberTheory.Langlands.PNT.Disc
import OAI.NumberTheory.Langlands.PNT.SharpPrime

/-!
# Fixed-prime recurrence
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Frequency

set_option autoImplicit false

theorem monicR : MonicR := by
  let := PNT.sharpPrimeTheorem
  let := PNT.discBound
  let := waveReady
  exact speak (@Away.Weights.front _ _ WaveReady.incidence WaveReady.restrict)

end OAI.NumberTheory.Langlands.WeightMonodromy.Frequency
