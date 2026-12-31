module

public import OAI.NumberTheory.Langlands.LatticeModifications.Denouement.ClimaxLaw.Climax
public import OAI.NumberTheory.Langlands.Law.Join
import OAI.NumberTheory.Langlands.LatticeModifications.Denouement.ClimaxProof
import OAI.NumberTheory.Langlands.BookClose
import OAI.NumberTheory.Langlands.LatticeModifications.Kneeboard.RecessProof
import OAI.NumberTheory.Langlands.LatticeModifications.Kneeboard.SpanClosure
import OAI.NumberTheory.Langlands.Calibration.LocalClosure
import OAI.NumberTheory.Langlands.Calibration.SwayClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Ocarina.PaidLaw.PaidClosure
import OAI.NumberTheory.Langlands.LatticeModifications.CurtainClosure
import OAI.NumberTheory.Langlands.LatticeModifications.SealClose
import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Close.ServiceClose
import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Close.AngleClose
import OAI.NumberTheory.Langlands.LatticeModifications.Denouement.Close.LetterClose

/-! Finale closure for split wages. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Denouement

public theorem ClimaxLaw.proved {N : Ac.{0}} [Tensor N] [Abel N] [Measured N]
    [TensorMeasured N] [AllLengths N]
    (join : Law.JoinPrinciple N) : ClimaxLaw N := by
  have := Price.InitialAPI.proved
  have := Lab.BookLaw.proved
  have := Kneeboard.RecessLaw.proved
  have := Kneeboard.spanLaw
  have := Calibration.local_closed join
  have := Calibration.sway_closed join
  have := Ocarina.PaidLaw.proved join
  have := CurtainLaw.proved join
  have := sealLaw
  have := Teller.Close.deposit
  have := Teller.Close.angle
  have := Close.letter
  exact climaxLaw

end OAI.NumberTheory.Langlands.LatticeModifications.Denouement
