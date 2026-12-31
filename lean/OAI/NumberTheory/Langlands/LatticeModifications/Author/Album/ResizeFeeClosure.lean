module

public import OAI.NumberTheory.Langlands.LatticeModifications.Author.Album.ResizeFee
import OAI.NumberTheory.Langlands.LatticeModifications.Author.Album.ResizeFeeProof
import OAI.NumberTheory.Langlands.LatticeModifications.Author.Album.RimProof
import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Period.Till.DrawProof
import OAI.NumberTheory.Langlands.LatticeModifications.Teller.PremiumProof
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Bullseye.StrikeProof
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Bullseye.TopUpProof
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.WidthClosure
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCanvas
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCast
import OAI.NumberTheory.Langlands.RFClosure
import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw.CloseDay
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge.DialLaw.CloseDial
import OAI.NumberTheory.Langlands.LatticeModifications.CloseSwitch
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CloseSea
import OAI.NumberTheory.Langlands.LatticeModifications.Teller.CloseSpark
import OAI.NumberTheory.Langlands.LatticeModifications.Chord.PlayClosure
import OAI.NumberTheory.Langlands.BookClose
import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Close.ServiceClose
import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Close.AngleClose
import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.PeriodClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.PrintingClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Author.Closure.LinkClosure

/-!
# Carrying across widths
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Author.Album

theorem resizeFeeLaw : ResizeFeeLaw := by
  have strike := @PIT.Bullseye.strike haveSwitchgear haveCanvasLaw haveCastLaw
    (@Test.rfLaw (@CanvasLaw.pricing haveCanvasLaw)) PIT.openWater PIT.harborCore
  have topUp := @PIT.Bullseye.topUpAPI haveCanvasLaw haveCastLaw Teller.haveSparkLaw
    Chord.playLaw Price.InitialAPI.proved Lab.BookLaw.proved
  have premium := @Teller.premiumAPI PIT.Forge.DialLaw.proved DayLaw.proved Emission.spanLaw
    strike topUp Teller.Close.deposit Teller.Close.angle haveCanvasLaw haveCastLaw
  have till := @Custodian.Period.LinkKit.toTillKit Closure.linkKit
  have draw := @Custodian.Period.Till.drawLaw Custodian.periodKit Custodian.printingKit till
  exact @resize_fee_law till Teller.Close.angle premium (@rimLaw draw)

end OAI.NumberTheory.Langlands.LatticeModifications.Author.Album
