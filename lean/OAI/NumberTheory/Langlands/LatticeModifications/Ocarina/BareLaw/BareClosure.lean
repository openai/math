module

public import OAI.NumberTheory.Langlands.LatticeModifications.Ocarina.BareLaw.Bare
public import OAI.NumberTheory.Langlands.Law.Join
import OAI.NumberTheory.Langlands.LatticeModifications.Ocarina.BareProof
import OAI.Logic.Langlands.Deliver
import OAI.NumberTheory.Langlands.Law.CoreClosure
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCast
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCanvas
import OAI.NumberTheory.Langlands.LatticeModifications.PiccoloLaw.PiccoloClosure
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CloseSea
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Rollout.ToolsProof
import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw.CloseDay
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge.EarlyBird

/-! # Bare patronage: closure -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Ocarina
open PIT

public theorem BareLaw.proved {N : Ac.{0}} [Tensor N] [Abel N] [Measured N]
    [TensorMeasured N] [AllLengths N]
    (join : Law.JoinPrinciple N) : BareLaw N := by
  have := openWater
  have := harborCore
  have := haveCastLaw
  have := Rollout.tools
  have := haveCanvasLaw
  have := PiccoloLaw.proved join
  have := bareHand
  have := DayLaw.proved
  have := Forge.burstLaw
  exact bareLaw _

end OAI.NumberTheory.Langlands.LatticeModifications.Ocarina
