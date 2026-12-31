module

public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Deposit.ReturnFlight
import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Berth.HangarProof
import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Deposit.TowerProof
import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Deposit.ReturnProof
import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw.CloseDay
import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Close.ServiceClose
import OAI.NumberTheory.Langlands.LatticeModifications.SealClose
import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Close.PierClose
import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Close.BillingClose
import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Close.LoginClose
import OAI.NumberTheory.Langlands.LatticeModifications.CloseSwitch
import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Close.FairwayClose
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CloseSea
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCanvas
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCast
import OAI.NumberTheory.Langlands.LatticeModifications.CashClose
import OAI.NumberTheory.Langlands.LatticeModifications.Teller.CloseSpark
import OAI.NumberTheory.Langlands.LatticeModifications.Chord.PlayClosure
import OAI.NumberTheory.Langlands.BookClose
import OAI.NumberTheory.Langlands.LatticeModifications.Chord.EngravingClosure
import OAI.NumberTheory.Langlands.LatticeModifications.ClosePush
import OAI.NumberTheory.Langlands.LatticeModifications.Test.CloseSlab
import OAI.NumberTheory.Langlands.LatticeModifications.CloseTill
import OAI.NumberTheory.Langlands.LatticeModifications.ClosePack
import OAI.NumberTheory.Langlands.Probe.Closure
import OAI.NumberTheory.Langlands.RFClosure

/-!
# Clearing the refinancing procedures

HangarLaw, TowerLaw, RoundTrip closures.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Teller.Close

public theorem hangar : Berth.HangarLaw := by
  have := sealLaw
  have := haveCanvasLaw
  have := haveCastLaw
  have := cashLaw
  have := Teller.haveSparkLaw
  have := Chord.playLaw
  have := Lab.BookLaw.proved
  have := Chord.engravingLaw
  have := havePushLaw
  have := Test.slabLaw
  have := Price.InitialAPI.proved
  have := tillLaw
  have := havePackLaw
  have := Test.rfLaw
  exact Teller.Berth.hangarLaw

public theorem tower : Deposit.TowerLaw := by
  have := DayLaw.proved
  have := deposit
  have := fairway
  have := pier
  have := login
  have := haveSwitchgear
  exact Teller.Deposit.towerLaw

public theorem roundTrip : Deposit.RoundTrip := by
  have := hangar
  have := tower
  have := deposit
  have := billing
  have := haveCastLaw
  have := haveCanvasLaw
  have := PIT.openWater
  have := Lab.BookLaw.proved
  have := sealLaw
  have := Price.InitialAPI.proved
  exact Teller.Deposit.roundTrip

end OAI.NumberTheory.Langlands.LatticeModifications.Teller.Close
