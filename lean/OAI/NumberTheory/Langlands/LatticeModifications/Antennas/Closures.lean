module

public import OAI.NumberTheory.Langlands.LatticeModifications.Antennas.MicLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Antennas.BeamLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Antennas.RailLaw
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.CloseBell
import OAI.NumberTheory.Langlands.LatticeModifications.Antennas.StockLaw
import OAI.NumberTheory.Langlands.LatticeModifications.Antennas.LinkBond
import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw.CloseDay
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCanvas
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCast
import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.TicketClosure
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge.DialLaw.CloseDial
import OAI.NumberTheory.Langlands.DG.DeepClose
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CloseSea
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CodePair
import OAI.NumberTheory.Langlands.LatticeModifications.CloseFasten
import OAI.NumberTheory.Langlands.LatticeModifications.SealClose
import OAI.NumberTheory.Langlands.BookClose

/-! Axis closure. -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Antennas

open PIT
open Emission

theorem haveMicLaw : MicLaw := by
  have := DayLaw.proved
  have := haveCanvasLaw
  have := haveCastLaw
  have := Shuttle.ticketLaw
  have := Forge.DialLaw.proved
  have := DG.roofLaw
  exact micLaw

theorem haveBeamLaw : BeamLaw := by
  have := DayLaw.proved
  have := bareHand
  have := pairMintLaw
  have := Forge.DialLaw.proved
  have := haveFastenLaw
  exact beamLaw (by intro _ K _; exact bellProof K .direct)

theorem haveRailLaw : RailLaw := by
  have := DayLaw.proved
  have := sealLaw
  have := Lab.BookLaw.proved
  have := Forge.DialLaw.proved
  exact railLaw

end OAI.NumberTheory.Langlands.LatticeModifications.Antennas
