module

public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Winter
import OAI.NumberTheory.Langlands.DG.DeepClose
import OAI.NumberTheory.Langlands.DG.Db.Closure
import OAI.NumberTheory.Langlands.BUP.UltraClosure
import OAI.NumberTheory.Langlands.Probe.Closure
import OAI.Logic.Langlands.Deliver
import OAI.CategoryTheory.Langlands.ZoomProof
import OAI.NumberTheory.Langlands.LatticeModifications.Console.BudgetClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Console.RaceClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Filler.ShuttleFillerClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.ThermalClosure
import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw.CloseDay
import OAI.NumberTheory.Langlands.LatticeModifications.SealClose
import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Twin.TwinClosure
import OAI.NumberTheory.Langlands.ProbeBlend
import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Snow.WinterImpl

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle

open CategoryTheory.Langlands

attribute [local instance]
  DG.Db.law DG.roofLaw BUP.law_closed DG.rangeLaw DG.strictifyLaw
  DG.moritaLaw DG.shuffleLaw Probe.broadAPI
  Console.race Filler.law zoomKit Console.budget
  thermal DayLaw.proved sealLaw Twin.law

theorem winter : Winter := by
  exact Snow.winterImpl

end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle
