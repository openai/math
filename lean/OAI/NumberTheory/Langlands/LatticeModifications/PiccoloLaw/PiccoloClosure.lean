module

public import OAI.NumberTheory.Langlands.LatticeModifications.Piccolo
public import OAI.NumberTheory.Langlands.Law.Join

import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Folio.PiccoloProof
import OAI.NumberTheory.Langlands.BUP.UltraClosure
import OAI.NumberTheory.Langlands.Law.CoreClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Spring.Spring
import OAI.NumberTheory.Langlands.DG.Db.Closure
import OAI.NumberTheory.Langlands.Calibration.PanelLitAPI.PanelClosure
import OAI.NumberTheory.Langlands.Calibration.LocalClosure

/-! # Activation of PiccoloLaw -/

namespace OAI.NumberTheory.Langlands.LatticeModifications

public theorem PiccoloLaw.proved {N : Ac.{0}} [Tensor N] [Abel N] [Measured N]
    [TensorMeasured N] [AllLengths N]
    (join : Law.JoinPrinciple N) : PiccoloLaw N := by
  have := Spring.canvas
  have := Spring.cast
  have := DG.Db.law
  have := Calibration.PanelLitAPI.proved join
  have := Calibration.local_closed join
  have := BUP.law_closed
  exact PIT.Folio.piccoloLaw

end OAI.NumberTheory.Langlands.LatticeModifications
