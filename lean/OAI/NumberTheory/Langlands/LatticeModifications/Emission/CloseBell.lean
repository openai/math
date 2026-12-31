module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.BareBasic
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Ringing
import OAI.NumberTheory.Langlands.Probe.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.CloseHall
import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw.CloseDay
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCanvas
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCast
import OAI.NumberTheory.Langlands.RFClosure
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CloseSea
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CodePair
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge.DialLaw.CloseDial
import OAI.NumberTheory.Langlands.LatticeModifications.SealClose

/-! Bare Bell closure. -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission

open PIT

theorem bellProof [Serre.Available.{0}] (K : Ac.{0}) [Tensor K] (c : Seal.Mode) : Bell K c := by
  have := haveHallLaw
  have := DayLaw.proved
  have := haveCanvasLaw
  have := haveCastLaw
  have := Test.rfLaw
  have := bareHand
  have := pairMintLaw
  have := Forge.DialLaw.proved
  have := sealLaw
  exact ringing K c

end OAI.NumberTheory.Langlands.LatticeModifications.Emission
