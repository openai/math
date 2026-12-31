module

public import OAI.NumberTheory.Langlands.FRep.Exceptional
public import OAI.NumberTheory.Langlands.AwayWeightsPurity
public import OAI.NumberTheory.Langlands.WeightMonodromy.Frequency.Recurrence
public import OAI.NumberTheory.Langlands.TraceAPI
public import OAI.NumberTheory.Langlands.PNT.PNTDensity
import OAI.NumberTheory.Langlands.Chevalley
import OAI.NumberTheory.Langlands.FRep.LocalFrob
import OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights.ImageProof
import OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights.NumberProof
import OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights.QProof
import OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights.Recur
import OAI.NumberTheory.Langlands.CompletelySplitBasic

/-!
# Packing up the weight proof, except for major separators
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights

set_option autoImplicit false

open PNT FRep

theorem mid [FrobeniusDensity] [WeightCyclo] [RecognitionTheorem]
    (r : Frequency.MonicR) : WeightTheorem := by
  let := FRep.indFrobAPI
  exact weightOfQ (proveQ
    (numberInput_of_unram FinPlace.eventually_absRamIdx) (attain r)
    (fun _ _ _ _ => FRep.Semisimple.tensor))

end OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights
