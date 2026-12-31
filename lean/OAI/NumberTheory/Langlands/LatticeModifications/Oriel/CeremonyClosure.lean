module

public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Annual
public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Reception
import OAI.NumberTheory.Langlands.BookClose
import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Gains
import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Harp
import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw.CloseDay
import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.HoodClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.IrisClosure
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCanvas
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCast
import OAI.NumberTheory.Langlands.LatticeModifications.SealClose
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CloseSea
import OAI.NumberTheory.Langlands.LatticeModifications.XP.ServiceClosure

/-! # Wiring: AnnualAPI, ReceptionAPI -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oriel

attribute [local instance]
  DayLaw.proved
  haveCastLaw
  haveCanvasLaw
  Oriel.whAPI
  XP.haveService
  Oriel.monocleAPI
  PIT.openWater
  PIT.harborCore
  Oriel.hoodAPI
  Oriel.bureauAPI
  Lab.BookLaw.proved
  sealLaw

theorem annualAPI : AnnualAPI := by
  exact Oriel.annualProof

theorem receptionAPI : ReceptionAPI := by
  let := Oriel.annualAPI
  exact Oriel.haveReception

end OAI.NumberTheory.Langlands.LatticeModifications.Oriel
