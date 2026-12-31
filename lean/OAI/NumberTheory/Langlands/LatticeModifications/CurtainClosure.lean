module

public import OAI.NumberTheory.Langlands.LatticeModifications.CurtainSampleLaw.CurtainSample
public import OAI.NumberTheory.Langlands.Law.Join

import OAI.NumberTheory.Langlands.LatticeModifications.CurtainProof
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.BookProofClosure
import OAI.NumberTheory.Langlands.Calibration.DyeAPI.DyeClosure
import OAI.NumberTheory.Langlands.BUP.UltraClosure
import OAI.NumberTheory.Langlands.Price.InitialProof
import OAI.NumberTheory.Langlands.Law.CoreClosure
import OAI.NumberTheory.Langlands.Law.EnvelopeClosure

import OAI.NumberTheory.Langlands.LatticeModifications.SealClose

/-! # Activation of CurtainLaw -/

namespace OAI.NumberTheory.Langlands.LatticeModifications

public theorem CurtainSampleLaw.proved {N : Ac.{0}} [Tensor N] [Abel N] [Measured N]
    [TensorMeasured N] [AllLengths N]
    (join : Law.JoinPrinciple N) : CurtainSampleLaw N := by
  have := Price.initialAPI_closed
  have := BUP.law_closed
  have := Lab.bookLaw
  have := Calibration.DyeAPI.proved join
  exact curtainSampleLaw

public theorem CurtainLaw.proved {N : Ac.{0}} [Tensor N] [Abel N] [Measured N]
    [TensorMeasured N] [AllLengths N]
    (join : Law.JoinPrinciple N) : CurtainLaw N := by
  have := Price.initialAPI_closed
  have := BUP.law_closed
  have := Lab.bookLaw
  have := Calibration.DyeAPI.proved join
  have := CurtainSampleLaw.proved join
  have := sealLaw
  exact curtainLaw

end OAI.NumberTheory.Langlands.LatticeModifications
