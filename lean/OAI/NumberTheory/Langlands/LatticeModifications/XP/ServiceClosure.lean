module

public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Service
public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Rise
import OAI.NumberTheory.Langlands.LatticeModifications.Aurora
import OAI.NumberTheory.Langlands.LatticeModifications.Wick
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CloseSea
import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Close.LoginClose
import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw.CloseDay
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge.DialLaw.CloseDial
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge.Wheeling
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge.EarlyBird
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CloseStone
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.Close
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.GridClosure
import OAI.NumberTheory.Langlands.LatticeModifications.CloseSwitch
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCanvas
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCast
import OAI.NumberTheory.Langlands.LatticeModifications.ClosePack
import OAI.NumberTheory.Langlands.RFClosure
import OAI.NumberTheory.Langlands.Probe.Closure

/-!
# XP Service closure

Local wiring (inherits outstanding debts of closure imports).
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.XP

attribute [local instance]
  PIT.openWater
  PIT.harborCore
  PIT.bareHand
  Teller.Close.login
  DayLaw.proved
  PIT.Forge.DialLaw.proved
  PIT.Forge.wheelLaw
  PIT.Forge.burstLaw
  PIT.keystoneLaw
  PIT.Upper.close
  PIT.gridLaw
  haveSwitchgear
  haveCanvasLaw
  haveCastLaw
  havePackLaw
  Test.rfLaw

public theorem haveService : Service := by
  exact service

attribute [local instance] haveService

public theorem haveRiseLaw : RiseLaw := by
  exact riseLaw

end OAI.NumberTheory.Langlands.LatticeModifications.XP
